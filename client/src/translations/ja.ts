import type { DeepPartialTranslation } from '../utils/DeepPartialTranslation'
import type { en } from './en'

export const ja: DeepPartialTranslation<typeof en> = {
  errorPage: {
    title: 'しまった！',
    description: 'おかしいことが起こった:',
    createIssue:
      '<issueLink>GitHub リポジトリ</issueLink>でイシューを作成してください。',
  },
  notFound: {
    title: 'このページは見つけられなかった',
    description:
      '<code>(404)</code> <code>{{pathname}}</code>というページは存在しないようです。',
    createIssue:
      '存在するべきだと思えば、<issueLink>GitHubリポジトリ</issueLink>でイシューを作成してください。',
  },
  legal: {
    englishBelow: '(英語訳は下方)',
    contact: '連絡:',
    contactDetails: '連絡先',
    technicalContact: '技術のための連絡',
    loadError: '連絡先を読み込めなかった。',
  },
  impressum: {
    title: '法的情報',
    legalForm: '法人形態:',
    vatId: '付加価値税登録番号:',
    vatIdBasis: '付加価値税法第27a条に基づき',
  },
  privacy: {
    title: 'プライバシーポリシー',
    collectedData:
      '当社のサーバーは、メタデータ（IPアドレス、ブラウザ、優先言語、オペレーティングシステムなど）およびユーザーがゲーム内に入力したデータを収集します。このデータは、Leanの出力を算出し、ユーザーに表示するために使用されます。この情報は、ユーザーがウェブサイトに滞在している間に保存され、その後直ちに削除されます。それに、サーバーでは匿名化され、集計された利用統計情報を保持しています。この統計には、個人を特定できる情報は一切含まれていません。また、ソフトウェアを改善するためにログも保存していますが、そこに含まれるデータは匿名化されています。',
    browserStorage:
      'We do not use cookies, but your preferences and game progress are stored in the browser as site data. In particular, your game progress is not saved on the server; if you delete your browser storage, it is completely gone.',
    serverLocation: '当社のサーバーの場所は{{location}}です。',
  },
  appBar: {
    backToLanding: 'ゲーム選択に戻る',
    back: '戻る',
    backToGame: 'ゲーム概要に戻る',
    backToWorld: 'ワールドに戻る',
    start: '始める',
    home: 'ゲームホームページ',
    previousLevel: '前のステージ',
    next: '次',
    nextLevel: '次のステージ',
    gameInfo: 'ゲーム情報',
    gameInfoTitle: 'ゲーム情報とクレジット',
    download: 'ダウンロード',
    downloadTitle: '進捗状況をダウンロード',
    upload: 'アップロード',
    uploadTitle: 'JSONから進捗状況を読み込む',
    erase: '消す',
    eraseTitle: '進捗をリセットする',
    impressum: '法的情報',
    privacy: 'プライバシーポリシー',
    preferences: '設定',
    github: 'LeanゲームのサーバーをGitHubで見てごらん',
    openMenu: 'メニューを開く',
    closeMenu: 'メニューを閉じる',
    openLanguageMenu: '言語メニューを開く',
    closeLanguageMenu: '言語メニューを閉じる',
  },
  preferences: {
    title: '設定',
    language: '言語',
    languageNote:
      'あるゲームが選択した言語で存在しない場合、この設定は適用されず、ゲームのデフォルト言語が使用されます。',
    layout: 'レイアウト',
    layouts: { mobile: 'モバイル', auto: '自動', desktop: 'デスクトップ' },
    showLockedInventory: 'ロックされていたアイテムを表示する',
    theme: '色',
    themes: { light: 'ライト', auto: '自動', dark: 'ダーク' },
    browserStorage: 'ブラウザのメモリー',
    browserStorageNote: '設定はブラウザのメモリーに保存されます。',
    reset: '初期設定に戻す',
  },
  import: {
    title: 'ゲームをインポートする',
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
    openPanel: '{{title}}を開く',
    closePanel: '{{title}}を閉じる',
  },
  game: {
    introduction: '序文',
    conclusion: '結末',
    chat: 'チャット',
    inventory: 'インベントリー',
  },
  chat: {
    nextHint: '次のヒント',
  },
  inventory: {
    symbols: '記号',
    theorems: '定理',
    tactics: 'タクティク',
    definitions: '定義',
    notUnlocked: 'まだアンロックされていない',
    notAvailable: 'このステージでは利用できない',
    insert: "'{{name}}'を挿入する",
    close: '閉じる',
    unlock: 'アンロック！',
    furtherDetails: '詳細',
    provenIn: '証明された:',
    introducedIn: '導入された:',
    mathlibDoc: 'Mathlib文献集',
    worldLevel: '{{world}}ステージ{{level}}',
  },
  typewriter: {
    execute: 'エグゼキュート',
    inputPlaceholder: 'タクティクを入力',
    retry: 'やり直す',
    retryTitle: 'ここから証明をやり直す',
    cancelEdit: '編集をキャンセル',
    failedCommand: 'コマンドは失敗しました',
    activeGoal: '現在の目標',
    goalN: '{{n}}番目の目標',
    goal: '目標',
    objects: 'オブジェクト',
    assumptions: '仮定',
    theorem: '定理',
    definition: '定義',
    levelCompleted: 'ステージクリア！🎉',
    goalSolved: '中間目標を解決！🎉',
    levelSolved: 'このステージは解決済みでした',
    noGoalsLeft: '目標が残っていない',
    noGoalsLeftDescription:
      'この意味はおそらく、警告を受けながらステージを解決したか、Leanで構文解析エラーが発生したことです。',
    startError: 'Leanサーバーを起動できなかった:',
    checkError: '証明を検証できなかった:',
  },
  popup: {
    close: '閉じる',
  },
  gameInfo: {
    progressSaving: {
      title: '進捗の保存',
      description:
        'ゲームが進捗状況をブラウザのローカルストレージに保存します。ストレージを削除すると、進捗状況が失われてしまいます！<br/>注意：ほとんどのブラウザでは、クッキーを削除するとローカルストレージ（または「ローカルサイトデータ」）も消去されます。必ず事前にゲームの進捗状況をダウンロードしてください！',
    },
    accessibility: {
      title: 'アクセシビリティ',
      description:
        'If you experience any accessibilty barriers, please get in contact with us! We are dedicated to address such barriers to the best of our abilities.',
    },
    development: {
      title: 'Development',
      description:
        'The game engine has been created by <strong>Alexander Bentkamp</strong>, <strong>Jon Eugster</strong>, under the lead of <strong>Markus Zibrowius</strong>. The source code of this Lean game engine is <githubLink>available on Github</githubLink>. If you experience any problems, please file an <issueLink>Issue on Github</issueLink> or get directly in contact.',
    },
    funding: {
      title: '資金提供',
      description:
        'このサーバーはハインリッヒ・ハイネ大学でホストされています。Leanゲームのソフトウェアは、<i>Stiftung Innovation in der Hochschullehre</i>の<i>Freiraum 2022</i>プログラムの助成を受けた<adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>というプロジェクトの一部として開発されました。行われている保守および開発は、<i>Renaissance Philanthropy</i>による<i>AI for Math Fund</i>を通じて、寛大に支援されています。',
    },
  },
  progress: {
    eraseTitle: '進捗を削除する？',
    eraseQuestion: '復元できないことの上で保存された進捗状況を削除してもよろしいですか？',
    deleteLevel: 'このステージを削除する',
    deleteWorld: 'このワールドを削除する',
    deleteAll: 'すべてを削除する',
    deleteAllWarning:
      "<p>すべてを削除すると、すべての証明と収集したアイテムが削除されてしまいます！まずは進捗状況をダウンロードしておくことをお勧めします。</p><p>(他のゲームの進捗状況は削除されません。)</p>",
    downloadAndDeleteAll: 'すべてをダウンロードして削除する',
    cancel: 'キャンセル',
    uploadTitle: '保存された進捗状況をアップロードする',
    uploadDescription:
      '<p>進捗を読み込むために保存された進捗状況のJSONファイルを選択してください。</p><p><strong>注意：</strong>これをすると、現在のゲームの進捗状況が削除されます！まずは <downloadLink>現在の進捗状況をダウンロード</downloadLink> することをご検討ください！</p>',
    selectFile: '進捗状況ファイル',
    invalidFile: 'このファイルは有効な進捗状況ファイルではありません：{{error}}',
    load: '選択したファイルを読み込む',
  },
  rules: {
    gameRules: 'ゲームのルール',
    levels: 'ステージ',
    tactics: 'タクティク',
    locked: 'ロックされた',
    unlocked: 'アンロックされた',
    none: 'なし',
    relaxed: '緩和した',
    regular: 'レギュラー',
    help: '<p>ゲームのルールは、ステージをスキップできるかどうか、証明にアンロックされたタクティクや定理だけが許可されるかどうかを決定します。</p><p>注：「アンロック」されたのタクティク（または定理）は、二つの要素によって決定される：一つは、現在のステージをクリアするために必要な最小限のタクティクのセット、もう一つは、他のステージにアンロックしたタクティクです。つまり、あるステージで <code>simp</code> をアンロックすれば、それ以降はどんなステージでも使用できるようになります。</p>',
  },
  landing: {
    title: 'Leanゲームのサーバー',
    subtitle:
      '定理証明支援系<leanLink>Lean</leanLink> <i>(Lean 4)</i> およびその数学ライブラリ <mathlibLink>mathlib</mathlibLink> の学習ゲームのレポジトリ',
    games: {
      loading: 'ゲームを読み込んでいます…',
      error: 'ゲームは読み込められなかった。',
      none: '利用可能なゲームはありません。',
      noneDev:
        'Local games are the folders next to this repository which contain a built game, i.e. a `.lake/gamedata/game.json`.',
    },
    tile: {
      prerequisites: '前提条件',
      prerequisitesTitle: 'このゲームを始める前に分かるべきこと',
      worlds: 'ワールド数',
      levels: 'ステージ数',
      languages: '言語',
    },
    overload: {
      title: '⚠️ サーバーの負荷は高すぎる',
      message:
        'サーバーの負荷が現在に高いから、新しいゲームの開始は一時的に利用できません。数分後に再度お試しください。',
      retry: 'もう一度試してみてください',
    },
    capacity: {
      title: 'サーバーの収容能力',
      description:
        'このサーバーは、本学のコンピュータ上でLeanを実行しているから、収容能力に限りがあります。約{{count}}の同時ゲームに対応できると推定します。',
      players: 'ゲーム内のプレイヤー数：<strong>{{count}}人</strong>',
      memory: 'RAM使用率：<strong>{{value}}%</strong>',
      cpu: 'CPU使用率：<strong>{{value}}%</strong>',
    },
    development: {
      title: '開発メモ',
      description:
        'ゲームやインフラストラクチャのほとんどは現在も開発中です。何か発生した問題について<issueLink>GitHub Issue</issueLink>を遠慮なく提出してください！',
    },
    newGames: {
      title: '新しいゲームを追加すること',
      template:
        '独自のゲーム制作を検討している場合は、<skeletonLink>GameSkeleton GitHubリポジトリ</skeletonLink>をテンプレートとして活用し、ゲームをサーバーに読み込んでプレイする方法も説明する<docsLink>Creating a game</docsLink>を読んでください。質問があったら、ぜひ問い合わせてください。',
      featured:
        "このページには、厳選され、手動で追加されたゲームだけが表示されています。連絡すれば、喜んでゲームの一覧に追加します。",
    },
    funding: {
      title: '資金提供',
      description:
        'このサーバーはハインリッヒ・ハイネ大学でホストされています。Leanゲームのソフトウェアは、<i>Stiftung Innovation in der Hochschullehre</i>の<i>Freiraum 2022</i>プログラムの助成を受けた<adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>というプロジェクトの一部として開発されました。行われている保守および開発は、<i>Renaissance Philanthropy</i>による<i>AI for Math Fund</i>を通じて、寛大に支援されています。',
    },
  },
} as const
