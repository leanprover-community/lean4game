export const en = {
  errorPage: {
    title: 'Oops!',
    description: 'Something unexpected happened:',
    createIssue:
      'Please create an issue at the <issueLink>GitHub repository</issueLink>.',
  },
  notFound: {
    title: 'This page could not be found',
    description:
      '<code>(404)</code> page <code>{{pathname}}</code> seems not to exist.',
    createIssue:
      'If you believe it should, please create an issue at the <issueLink>GitHub repository</issueLink>.',
  },
  legal: {
    englishBelow: '(English version below)',
    contact: 'Contact:',
    contactDetails: 'Contact Details',
    technicalContact: 'Technical Contact',
    loadError: 'The contact information could not be loaded.',
  },
  impressum: {
    title: 'Impressum',
    legalForm: 'Legal form:',
    vatId: 'VAT identification number:',
    vatIdBasis: 'according to §27a Sales Tax Act',
  },
  privacy: {
    title: 'Privacy Policy',
    collectedData:
      'Our server collects metadata (such as IP address, browser, preferred language, operating system) and the data that the user enters into the game. The data is used to compute the Lean output and display it to the user. The information will be stored as long as the user stays on our website and will be deleted immediately afterwards. In addition, the server keeps anonymous and aggregated usage statistics. These contain no information that would allow them to be traced back to individual persons. We also keep logs to improve our software, but the contained data is anonymised.',
    browserStorage:
      'We do not use cookies, but your preferences and game progress are stored in the browser as site data. In particular, your game progress is not saved on the server; if you delete your browser storage, it is completely gone.',
    serverLocation: 'Our server is located in {{location}}.',
  },
  appBar: {
    backToLanding: 'Back to games selection',
    back: 'Back',
    backToGame: 'Back to the game overview',
    start: 'Start',
    home: 'Home',
    previousLevel: 'Previous level',
    next: 'Next',
    nextLevel: 'Next level',
    gameInfo: 'Game Info',
    gameInfoTitle: 'Game Info & Credits',
    download: 'Download',
    downloadTitle: 'Download progress',
    upload: 'Upload',
    uploadTitle: 'Load progress from JSON',
    erase: 'Erase',
    eraseTitle: 'Clear progress',
    impressum: 'Impressum',
    privacy: 'Privacy Policy',
    preferences: 'Preferences',
    feedback: 'Feedback',
    feedbackTitle: 'Report a bug or give feedback',
    github: 'View the Lean Game Server on GitHub',
    openMenu: 'Open menu',
    closeMenu: 'Close menu',
    openLanguageMenu: 'Open language menu',
    closeLanguageMenu: 'Close language menu',
  },
  preferences: {
    title: 'Preferences',
    language: 'Language',
    languageNote:
      "If a game does not exist in the selected language, this setting has no effect and the game's default language is used.",
    layout: 'Layout',
    layouts: { mobile: 'Mobile', auto: 'Auto', desktop: 'Desktop' },
    showLockedInventory: 'Show locked inventory items',
    showInventoryTypes: 'Show types in inventory',
    input: 'Input',
    abbreviationCharacter: 'Abbreviation character',
    abbreviationCharacterNote:
      'Unicode symbols are typed as abbreviations starting with this character, e.g. {{character}}to for →.',
    theme: 'Theme',
    themes: { light: 'Light', auto: 'Auto', dark: 'Dark' },
    accessibility: 'Accessibility',
    focusBorders: 'Show uniform focus borders',
    focusBordersDescription:
      'Activates focus borders, where they are disabled or customised by default: input fields, chat messages, typewriter steps, …',
    browserStorage: 'Browser Storage',
    browserStorageNote: 'Preferences are stored in the browser storage.',
    reset: 'Reset to default',
  },
  import: {
    title: 'Import a game',
    description:
      'A game needs to be published as public github repo and have a running CI workflow \
      which builds the game and uploads a github artifact. Make sure your game has the \
      worklow from <skeletonLink>GameSkeleton</skeletonLink>.',
    owner: 'Github User',
    repo: 'Repository',
    start: 'Start import',
    messages: 'Server messages',
    states: {
      running: 'Importing…',
      done: 'The import has finished.',
      failed: 'The import has failed.',
    },
    invalidName: 'This is not a valid owner or repository name.',
    rateLimited:
      'This game has been imported too often. Try again in {{seconds}} s.',
    startError: 'The import could not be started: {{error}}',
    statusError: 'The status of the import could not be loaded: {{error}}',
  },
  masks: {
    select: 'Choose the interface',
    proof: 'Proof',
    checking: 'Checking the proof…',
    phase: {
      starting: 'Starting Lean…',
      loading: 'Loading the libraries of the game…',
      loadingHint: 'The first time can take a while.',
      checking: 'Checking the proof…',
    },
    elapsed: '{{seconds}} s',
    transcript: 'Messages',
    inserted: "Inserted '{{text}}'",
    noGoal: 'There is no goal to insert at',
    copied: "Copied '{{text}}' to the clipboard",
    copyFailed: "Could not copy '{{text}}' to the clipboard",
    copyCode: 'Copy the code',
    copiedCode: 'Copied the code to the clipboard',
    copyCodeFailed: 'Could not copy the code to the clipboard',
    line: 'Line {{line}}',
    kinds: {
      error: 'Error',
      warning: 'Warning',
      information: 'Information',
      introduction: 'Introduction',
      hint: 'Hint',
      conclusion: 'Conclusion',
    },
    // the name of each mask, see `Mask`
    name_typewriter: 'Typewriter',
    name_raw: 'Raw code',
  },
  layout: {
    openPanel: 'Open {{title}}',
    closePanel: 'Close {{title}}',
  },
  game: {
    introduction: 'Introduction',
    conclusion: 'Conclusion',
    chat: 'Chat',
    inventory: 'Inventory',
    worldOverview: 'Choose a Level',
  },
  chat: {
    nextHint: 'Next hint',
  },
  inventory: {
    symbols: 'Symbols',
    search: 'Search theorems, tactics, definitions',
    clearSearch: 'Clear the search',
    noResults: 'Nothing found',
    theorems: 'Theorems',
    tactics: 'Tactics',
    definitions: 'Definitions',
    notUnlocked: 'Not unlocked yet',
    notAvailable: 'Not available in this level',
    cannotInsert: 'Cannot insert item in this context',
    openDoc: 'Click to open documentation',
    insert: "Insert '{{name}}'",
    close: 'Close',
    unlock: 'Unlock this item!',
    furtherDetails: 'Further details',
    provenIn: 'Proven in:',
    introducedIn: 'Introduced in:',
    mathlibDoc: 'Mathlib documentation',
    worldLevel: '{{world}} level {{level}}',
  },
  typewriter: {
    execute: 'Execute',
    inputPlaceholder: 'Enter a tactic',
    history: 'History',
    historyTitle: 'Shift+↑/↓ to browse earlier commands',
    retry: 'Retry',
    retryTitle: 'Retry proof from here',
    cancelEdit: 'Cancel editing',
    failedCommand: 'Failed command',
    activeGoal: 'Active Goal',
    goalN: 'Goal {{n}}',
    goal: 'Goal',
    objects: 'Objects',
    assumptions: 'Assumptions',
    theorem: 'Theorem',
    definition: 'Definition',
    levelCompleted: 'Level completed! 🎉',
    goalSolved: 'Intermediate goal solved! 🎉',
    levelSolved: 'Level has once been solved successfully',
    noGoalsLeft: 'no goals left',
    noGoalsLeftDescription:
      'This probably means you solved the level with warnings or Lean encountered a parsing error.',
    startError: 'The Lean server could not be started:',
    checkError: 'The proof could not be checked:',
  },
  popup: {
    close: 'Close',
  },
  gameInfo: {
    progressSaving: {
      title: 'Progress saving',
      description:
        'The game stores your progress in your local browser storage. If you delete it, your progress will be lost!<br/>Warning: In most browsers, deleting cookies will also clear the local storage (or "local site data"). Make sure to download your game progress first!',
    },
    accessibility: {
      title: 'Accessibility',
      description:
        'If you experience any accessibilty barriers, please get in contact with us! We are dedicated to address such barriers to the best of our abilities.',
    },
    development: {
      title: 'Development',
      description:
        'The game engine has been created by <strong>Alexander Bentkamp</strong>, <strong>Jon Eugster</strong>, under the lead of <strong>Markus Zibrowius</strong>. The source code of this Lean game engine is <githubLink>available on Github</githubLink>. If you experience any problems, please file an <issueLink>Issue on Github</issueLink> or get directly in contact.',
    },
    funding: {
      title: 'Funding',
      description:
        'This server is hosted at Heinrich Heine University Düsseldorf. The leangame software was developed as part of the project <adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>, funded by the programme <i>Freiraum 2022</i> of the <i>Stiftung Innovation in der Hochschullehre</i>. Ongoing maintenance and development are generously supported by <i>Renaissance Philanthropy</i> through the <i>AI for Math Fund</i>.',
    },
  },
  feedback: {
    title: 'Feedback',
    intro:
      'Ideas or problems? Please create a Github issue and tell us about it!',
    where: 'Which Repo?',
    game: "the game's content, hints, text, levels, …",
    server: 'the website, server, interface texts, …',
    screenshot: 'Attach a screenshot of the page',
    takeScreenshot: 'Take screenshot',
    screenshotPreview: 'Screenshot of the page',
    screenshotCopied:
      'The screenshot is in the clipboard: paste it into the issue with Ctrl+V.',
    screenshotDownloaded:
      'The screenshot was downloaded as {{file}}: drag it into the issue.',
    screenshotFailed: 'The screenshot could not be taken.',
    notePage: 'The address of this page is added to the issue.',
    noteCode:
      'The address of this page and your current proof are added to the issue.',
    openIssue: 'Create issue on GitHub',
  },
  progress: {
    eraseTitle: 'Delete Progress?',
    eraseQuestion: 'Do you want to delete your saved progress irreversibly?',
    deleteLevel: 'Delete this Level',
    deleteWorld: 'Delete this World',
    deleteAll: 'Delete Everything',
    deleteAllWarning:
      "<p>Deleting everything will delete all your proofs and your collected inventory! It's recommended to download your progress first.</p><p>(Saves from other games are not deleted.)</p>",
    downloadAndDeleteAll: 'Download & Delete everything',
    cancel: 'Cancel',
    uploadTitle: 'Upload Saved Progress',
    uploadDescription:
      '<p>Select a JSON file with the saved game progress to load your progress.</p><p><strong>Warning:</strong> This will delete your current game progress! Consider <downloadLink>downloading your current progress</downloadLink> first!</p>',
    selectFile: 'Progress file',
    invalidFile: 'This is not a valid progress file: {{error}}',
    load: 'Load selected file',
  },
  rules: {
    gameRules: 'Game Rules',
    levels: 'levels',
    tactics: 'tactics',
    locked: 'locked',
    unlocked: 'unlocked',
    none: 'none',
    relaxed: 'relaxed',
    regular: 'regular',
    help: '<p>Game rules determine if it is allowed to skip levels and if the games runs checks to only allow unlocked tactics and theorems in proofs.</p><p>Note: "Unlocked" tactics (or theorems) are determined by two things: The set of minimal tactics needed to solve a level, plus any tactics you unlocked in another level. That means if you unlock <code>simp</code> in a level, you can use it henceforth in any level.</p>',
  },
  landing: {
    title: 'Lean Game Server',
    subtitle:
      'A repository of learning games for the proof assistant <leanLink>Lean</leanLink> <i>(Lean 4)</i> and its mathematical library <mathlibLink>mathlib</mathlibLink>',
    games: {
      loading: 'Loading games…',
      error: 'The games could not be loaded.',
      none: 'No games available.',
      noneDev:
        'Local games are the folders next to this repository which contain a built game, i.e. a `.lake/gamedata/game.json`.',
    },
    tile: {
      prerequisites: 'Prerequisites',
      prerequisitesTitle: 'What you should know before playing this game.',
      worlds: 'Worlds',
      levels: 'Levels',
      languages: 'Languages',
      url: 'Link',
    },
    overload: {
      title: '⚠️ High server load',
      message:
        'The server is currently at high capacity, so starting new games is temporarily disabled. Please try again in a few minutes.',
      retry: 'Try again',
    },
    capacity: {
      title: 'Server capacity',
      description:
        'As this server runs Lean on our university machines, it has a limited capacity. We estimate that our setup will support around {{count}} simultaneous games.',
      players: 'Active players: <strong>{{count}}</strong>',
      memory: 'RAM: <strong>{{value}} %</strong> used.',
      cpu: 'CPU: <strong>{{value}} %</strong> used.',
    },
    development: {
      title: 'Development notes',
      description:
        'Most aspects of the games and the infrastructure are still in development. Feel free to file a <issueLink>GitHub Issue</issueLink> about any problems you experience!',
    },
    newGames: {
      title: 'Adding new games',
      template:
        'If you are considering writing your own game, you should use the <skeletonLink>GameSkeleton GitHub Repo</skeletonLink> as a template and read <docsLink>How to Create a Game</docsLink>, which also explains how to load your game into the server and play it. We encourage you to contact us if you have any questions.',
      featured:
        "Featured games on this page are added manually. Please get in contact and we'll happily add yours.",
    },
    externalGames: {
      title: 'External Lean Games',
      description:
        'The links here redirect to external games, which are not hosted by this game server.',
    },
    funding: {
      title: 'Funding',
      description:
        'This server is hosted at Heinrich Heine University Düsseldorf. The leangame software was developed as part of the project <adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>, funded by the programme <i>Freiraum 2022</i> of the <i>Stiftung Innovation in der Hochschullehre</i>. Ongoing maintenance and development are generously supported by <i>Renaissance Philanthropy</i> through the <i>AI for Math Fund</i>.',
    },
  },
} as const
