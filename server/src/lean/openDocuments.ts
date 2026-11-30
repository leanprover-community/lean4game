import type { LeanInstance } from './leanInstances.js'

/*
This file provides basic functionality to open, modify, and close a file in the Lean server.
It implements a queue which ensures that every instance only has one active check and at
most one in queue any further request replaces the queued one.
*/

/** A queued check was replaced by a newer one before it started. */
export class CheckSupersededError extends Error {
  constructor() {
    super('Superseded by a newer check')
  }
}

/** A check took longer than `CHECK_TIMEOUT_MS`. */
export class CheckTimeoutError extends Error {
  constructor() {
    super('Proof check timed out')
  }
}

/** The Lean server of the instance has exited, e.g. it crashed or was stopped. */
export class LeanExitedError extends Error {
  constructor() {
    super('Lean server exited')
  }
}

const CHECK_TIMEOUT_MS = Number(process.env.LEAN_CHECK_TIMEOUT_MS) || 120_000

interface QueuedCheck {
  /** the level of the check, e.g. `Addition/3` */
  level: string
  task: () => Promise<unknown>
  onAbort: (reason: CheckTimeoutError | CheckSupersededError) => void
  resolve: (value: any) => void
  reject: (reason: unknown) => void
}

interface CheckSlot {
  instance: LeanInstance
  running: boolean
  /** the running check */
  current?: QueuedCheck
  /** rejects the running check, see `runCheck` */
  abort?: (reason: CheckTimeoutError | CheckSupersededError) => void
  /** the document of the running check, see `syncDoc` */
  uri?: string
  /** close `uri` once the running check is settled, see `closeOldDocs` */
  closeUri?: boolean
  queued?: QueuedCheck
  /** the instance has exited, see `forgetInstanceDocs` */
  closed?: boolean
}

const slots = new Map<string, CheckSlot>()

/**
 * Runs `task` once the running check of the instance is done. A check which is
 * still waiting is replaced and rejected with `CheckSupersededError`.
 *
 * The running check is aborted, i.e. rejected after calling `onAbort`, with
 * `CheckTimeoutError` after `CHECK_TIMEOUT_MS`, or with `CheckSupersededError` once a
 * check of another level is waiting, as the player has left its level. The next check
 * starts right away, even if the Lean server is still working on the old one.
 */
export function scheduleCheck<T>(
  instance: LeanInstance,
  level: string,
  task: () => Promise<T>,
  onAbort: (reason: CheckTimeoutError | CheckSupersededError) => void,
): Promise<T> {
  // a slot created now would never be freed, see `forgetInstanceDocs`
  if (instance.status === 'exited') return Promise.reject(new LeanExitedError())
  let slot = slots.get(instance.id)
  if (!slot) {
    slot = { instance, running: false }
    slots.set(instance.id, slot)
  }
  return new Promise<T>((resolve, reject) => {
    const check = { level, task, onAbort, resolve, reject }
    if (!slot.running) {
      runCheck(slot, check)
      return
    }
    slot.queued?.reject(new CheckSupersededError())
    slot.queued = check
    if (slot.current?.level !== level) slot.abort?.(new CheckSupersededError())
  })
}

/** Whether a check of the instance is running */
export function isCheckRunning(instanceId: string): boolean {
  return slots.get(instanceId)?.running ?? false
}

function runCheck(slot: CheckSlot, check: QueuedCheck): void {
  slot.running = true
  slot.current = check
  const aborted = new Promise<never>((_, reject) => {
    slot.abort = reason => {
      slot.abort = undefined
      check.onAbort(reason)
      reject(reason)
    }
  })
  const timer = setTimeout(
    () => slot.abort?.(new CheckTimeoutError()),
    CHECK_TIMEOUT_MS,
  )
  Promise.race([check.task(), aborted])
    .then(check.resolve, check.reject)
    .finally(() => {
      clearTimeout(timer)
      if (slot.closed) return
      slot.current = undefined
      slot.abort = undefined
      // before the next check, which may open the document again
      if (slot.closeUri && slot.uri) void closeDoc(slot.instance, slot.uri)
      slot.uri = undefined
      slot.closeUri = undefined
      const next = slot.queued
      slot.queued = undefined
      if (next) runCheck(slot, next)
      else slot.running = false
    })
}

/** A document kept open in the Lean server */
export interface OpenDoc {
  uri: string
  version: number
  text: string
}

const MAX_OPEN_DOCS = Math.max(1, Number(process.env.LEAN_MAX_OPEN_DOCS) || 2)

/** All currently open documents.
 * Inside the map, the most recently used document always comes last
 */
const openDocs = new Map<string, Map<string, OpenDoc>>()

/**
 * Forgets the open documents of an instance whose process has exited, and rejects its
 * running and queued check with `LeanExitedError`, instead of letting the player wait for
 * the timeout.
 */
export function forgetInstanceDocs(instanceId: string): void {
  openDocs.delete(instanceId)
  const slot = slots.get(instanceId)
  if (slot) {
    slot.closed = true
    slot.current?.reject(new LeanExitedError())
    slot.queued?.reject(new LeanExitedError())
    slot.current = undefined
    slot.queued = undefined
    slots.delete(instanceId)
  }
}

/**
 * Close a document. If `expected` is given, only if it is still that document,
 * so that a check which timed out can't close the document of a newer check.
 */
export async function closeDoc(
  instance: LeanInstance,
  uri: string,
  expected?: OpenDoc,
): Promise<void> {
  const docs = openDocs.get(instance.id)
  if (!docs?.has(uri)) return
  if (expected && docs.get(uri) !== expected) return
  docs.delete(uri)
  // its file worker stops, and with it the progress reports
  instance.processing.delete(uri)
  await instance.client
    .notify('textDocument/didClose', { textDocument: { uri } })
    .catch(() => {})
}

/** Opens a new document or updates its content if already open */
export async function syncDoc(
  instance: LeanInstance,
  uri: string,
  text: string,
): Promise<OpenDoc> {
  // an entry created now would never be freed, see `forgetInstanceDocs`
  if (instance.status === 'exited') throw new LeanExitedError()
  // only checks sync documents, so the slot exists
  const slot = slots.get(instance.id)
  if (slot) slot.uri = uri
  let docs = openDocs.get(instance.id)
  if (!docs) {
    docs = new Map()
    openDocs.set(instance.id, docs)
  }
  let doc = docs.get(uri)
  if (!doc) {
    doc = await openNewDoc(instance, docs, uri, text)
  } else if (doc.text !== text) {
    doc.version++
    doc.text = text
    await instance.client.notify('textDocument/didChange', {
      textDocument: { uri, version: doc.version },
      contentChanges: [{ text }],
    })
  }
  // move file to the end and delete files which haven't been used the longest
  docs.delete(uri)
  docs.set(uri, doc)
  await closeOldDocs(instance, docs)
  return doc
}

/**
 * Opens a document unless it is already open, e.g. to let Lean load its imports before
 * the first check. Unlike `syncDoc`, it neither changes nor moves an open document.
 */
export async function openDocIfClosed(
  instance: LeanInstance,
  uri: string,
  text: string,
): Promise<void> {
  if (instance.status === 'exited') throw new LeanExitedError()
  let docs = openDocs.get(instance.id)
  if (!docs) {
    docs = new Map()
    openDocs.set(instance.id, docs)
  }
  if (docs.has(uri)) return
  await openNewDoc(instance, docs, uri, text)
  await closeOldDocs(instance, docs)
}

async function openNewDoc(
  instance: LeanInstance,
  docs: Map<string, OpenDoc>,
  uri: string,
  text: string,
): Promise<OpenDoc> {
  const doc = { uri, version: 1, text }
  // before awaiting, so that a second call for the same document doesn't open it again
  docs.set(uri, doc)
  await instance.client.notify('textDocument/didOpen', {
    textDocument: { uri, languageId: 'lean4', version: doc.version, text },
    // never let a check build the game or its dependencies. Imported games must come fully built.
    dependencyBuildMode: 'never',
  })
  return doc
}

/** Closes the documents which haven't been used the longest, above `MAX_OPEN_DOCS` */
async function closeOldDocs(
  instance: LeanInstance,
  docs: Map<string, OpenDoc>,
): Promise<void> {
  const slot = slots.get(instance.id)
  let excess = docs.size - MAX_OPEN_DOCS
  for (const oldUri of docs.keys()) {
    if (excess-- <= 0) break
    // closing it now would fail the running check, e.g. on a preload
    if (oldUri === slot?.uri) {
      slot.closeUri = true
      continue
    }
    await closeDoc(instance, oldUri)
  }
}
