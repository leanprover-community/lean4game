import { atomWithStorage } from 'jotai/utils'

import { conditionalStorage } from '../utils/conditional-storage'

export const showFlagsAtom = atomWithStorage<boolean>(
  'flags',
  false,
  conditionalStorage(false),
  { getOnInit: true },
)
