import type { DeepPartialTranslation } from '../utils/DeepPartialTranslation'
import type { en } from './en'

export const ptBR: DeepPartialTranslation<typeof en> = {
  errorPage: {
    title: 'Ops!',
    description: 'Algo inesperado aconteceu:',
    createIssue:
      'Abra uma issue no <issueLink>repositório do GitHub</issueLink>.',
  },
  notFound: {
    title: 'Esta página não foi encontrada',
    description:
      '<code>(404)</code> A página <code>{{pathname}}</code> parece não existir.',
    createIssue:
      'Se você acha que ela deveria existir, abra uma issue no <issueLink>repositório do GitHub</issueLink>.',
  },
  legal: {
    englishBelow: '(Versão em inglês abaixo)',
    contact: 'Contato:',
    contactDetails: 'Dados de contato',
    technicalContact: 'Contato técnico',
    loadError: 'Não foi possível carregar as informações de contato.',
  },
  impressum: {
    title: 'Impressum',
    legalForm: 'Forma jurídica:',
    vatId: 'Número de identificação fiscal (VAT):',
    vatIdBasis: 'conforme §27a Sales Tax Act',
  },
  privacy: {
    title: 'Política de privacidade',
    collectedData:
      'Nosso servidor coleta metadados (como endereço IP, navegador, idioma preferido, sistema operacional) e os dados que o usuário digita no jogo. Esses dados são usados para calcular a saída do Lean e exibi-la ao usuário. As informações ficam armazenadas enquanto o usuário permanece em nosso site e são apagadas imediatamente depois. Além disso, o servidor mantém estatísticas de uso anônimas e agregadas. Elas não contêm nenhuma informação que permita identificar pessoas individuais. Também mantemos registros (logs) para melhorar nosso software, mas os dados neles contidos são anonimizados.',
    browserStorage:
      'Não usamos cookies, mas suas configurações e seu progresso no jogo são guardados no navegador como dados do site. Em particular, seu progresso não é salvo no servidor; se você apagar o armazenamento do navegador, ele se perde por completo.',
    serverLocation: 'Localização do nosso servidor: {{location}}.',
  },
  appBar: {
    backToLanding: 'Voltar à seleção de jogos',
    back: 'Voltar',
    backToGame: 'Voltar à visão geral do jogo',
    backToWorld: 'Voltar ao mundo',
    start: 'Começar',
    home: 'Início',
    previousLevel: 'Nível anterior',
    next: 'Próximo',
    nextLevel: 'Próximo nível',
    gameInfo: 'Informações do jogo',
    gameInfoTitle: 'Informações do jogo e créditos',
    download: 'Baixar',
    downloadTitle: 'Baixar progresso',
    upload: 'Enviar',
    uploadTitle: 'Carregar progresso de JSON',
    erase: 'Apagar',
    eraseTitle: 'Limpar progresso',
    impressum: 'Impressum',
    privacy: 'Política de privacidade',
    preferences: 'Preferências',
    github: 'Ver o servidor de jogos Lean no GitHub',
    openMenu: 'Abrir menu',
    closeMenu: 'Fechar menu',
    openLanguageMenu: 'Abrir menu de idiomas',
    closeLanguageMenu: 'Fechar menu de idiomas',
  },
  preferences: {
    title: 'Preferências',
    language: 'Idioma',
    languageNote:
      'Se um jogo não existir no idioma selecionado, esta configuração não tem efeito e o idioma padrão do jogo é usado.',
    layout: 'Layout',
    layouts: {
      mobile: 'Celular',
      auto: 'Automático',
      desktop: 'Desktop',
    },
    showLockedInventory: 'Mostrar itens bloqueados do inventário',
    theme: 'Tema',
    themes: {
      light: 'Claro',
      auto: 'Automático',
      dark: 'Escuro',
    },
    browserStorage: 'Armazenamento do navegador',
    browserStorageNote:
      'As configurações são salvas no armazenamento do navegador.',
    reset: 'Restaurar padrões',
  },
  import: {
    title: 'Importar um jogo',
    description:
      'O jogo precisa estar publicado em um repositório público no GitHub e ter um workflow de CI ativo que compile o jogo e envie um artefato para o GitHub. Verifique se o seu jogo tem o workflow do <skeletonLink>GameSkeleton</skeletonLink>.',
    owner: 'Usuário do GitHub',
    repo: 'Repositório',
    start: 'Iniciar importação',
    messages: 'Mensagens do servidor',
    states: {
      running: 'Importando…',
      done: 'A importação foi concluída.',
      failed: 'A importação falhou.',
    },
    invalidName: 'Este não é um nome válido de usuário ou repositório.',
    rateLimited:
      'Este jogo foi importado com muita frequência. Tente de novo em {{seconds}} s.',
    startError: 'Não foi possível iniciar a importação: {{error}}',
    statusError: 'Não foi possível carregar o status da importação: {{error}}',
  },
  masks: {
    select: 'Escolher a interface',
    proof: 'Prova',
    checking: 'Verificando a prova…',
    phase: {
      starting: 'Iniciando o Lean…',
      loading: 'Carregando as bibliotecas do jogo…',
      loadingHint: 'A primeira vez pode demorar um pouco.',
      checking: 'Verificando a prova…',
    },
    elapsed: '{{seconds}} s',
    transcript: 'Mensagens',
    inserted: "'{{text}}' inserido",
    noGoal: 'Não há nenhum objetivo onde inserir o item',
    copied: "'{{text}}' copiado para a área de transferência",
    copyFailed:
      "Não foi possível copiar '{{text}}' para a área de transferência",
    line: 'Linha {{line}}',
    kinds: {
      error: 'Erro',
      warning: 'Aviso',
      information: 'Informação',
      introduction: 'Introdução',
      hint: 'Dica',
      conclusion: 'Conclusão',
    },
    name_typewriter: 'Máquina de escrever',
    name_raw: 'Código-fonte',
  },
  layout: {
    openPanel: 'Abrir {{title}}',
    closePanel: 'Fechar {{title}}',
  },
  game: {
    introduction: 'Introdução',
    conclusion: 'Conclusão',
    chat: 'Chat',
    inventory: 'Inventário',
  },
  chat: {
    nextHint: 'Próxima dica',
  },
  inventory: {
    symbols: 'Símbolos',
    theorems: 'Teoremas',
    tactics: 'Táticas',
    definitions: 'Definições',
    notUnlocked: 'Ainda não desbloqueado',
    notAvailable: 'Não disponível neste nível',
    insert: "Inserir '{{name}}'",
    close: 'Fechar',
    unlock: 'Desbloqueie este item!',
    furtherDetails: 'Mais detalhes',
    provenIn: 'Provado em:',
    introducedIn: 'Introduzido em:',
    mathlibDoc: 'Documentação do Mathlib',
    worldLevel: '{{world}} nível {{level}}',
  },
  typewriter: {
    execute: 'Executar',
    inputPlaceholder: 'Digite uma tática',
    retry: 'Tentar de novo',
    retryTitle: 'Tentar a prova de novo a partir daqui',
    cancelEdit: 'Cancelar edição',
    failedCommand: 'Comando que falhou',
    activeGoal: 'Objetivo ativo',
    goalN: 'Objetivo {{n}}',
    goal: 'Objetivo',
    objects: 'Objetos',
    assumptions: 'Hipóteses',
    theorem: 'Teorema',
    definition: 'Definição',
    levelCompleted: 'Nível completado! 🎉',
    goalSolved: 'Objetivo intermediário resolvido! 🎉',
    levelSolved: 'O nível já foi resolvido com sucesso',
    noGoalsLeft: 'nenhum objetivo restante',
    noGoalsLeftDescription:
      'Isso provavelmente significa que você resolveu o nível com avisos ou que o Lean encontrou um erro de análise sintática.',
    startError: 'Não foi possível iniciar o servidor Lean:',
    checkError: 'Não foi possível verificar a prova:',
  },
  popup: {
    close: 'Fechar',
  },
  gameInfo: {
    progressSaving: {
      title: 'Salvamento do progresso',
      description:
        'O jogo guarda seu progresso no armazenamento local do navegador. Se você apagá-lo, seu progresso será perdido!<br/>Atenção: na maioria dos navegadores, apagar os cookies também limpa o armazenamento local (ou "dados locais do site"). Baixe seu progresso antes!',
    },
    accessibility: {
      title: 'Acessibilidade',
      description:
        'Se você encontrar qualquer barreira de acessibilidade, entre em contato conosco! Temos o compromisso de resolver essas barreiras da melhor forma possível.',
    },
    development: {
      title: 'Desenvolvimento',
      description:
        'O motor do jogo foi criado por <strong>Alexander Bentkamp</strong>, <strong>Jon Eugster</strong>, sob a liderança de <strong>Markus Zibrowius</strong>. O código-fonte deste motor de jogos Lean está <githubLink>disponível no Github</githubLink>. Se você tiver algum problema, abra uma <issueLink>Issue no Github</issueLink> ou entre em contato diretamente.',
    },
    funding: {
      title: 'Financiamento',
      description:
        'Este servidor é hospedado na Heinrich Heine University Düsseldorf. O software leangame foi desenvolvido como parte do projeto <adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>, financiado pelo programa <i>Freiraum 2022</i> da <i>Stiftung Innovation in der Hochschullehre</i>. A manutenção e o desenvolvimento contínuos contam com o generoso apoio da <i>Renaissance Philanthropy</i> por meio do <i>AI for Math Fund</i>.',
    },
  },
  progress: {
    eraseTitle: 'Excluir progresso?',
    eraseQuestion:
      'Você quer excluir seu progresso salvo de forma irreversível?',
    deleteLevel: 'Excluir este nível',
    deleteWorld: 'Excluir este mundo',
    deleteAll: 'Excluir tudo',
    deleteAllWarning:
      '<p>Excluir tudo vai apagar todas as suas provas e seu inventário coletado! Recomendamos baixar seu progresso antes.</p><p>(Os salvamentos de outros jogos não são excluídos.)</p>',
    downloadAndDeleteAll: 'Baixar e excluir tudo',
    cancel: 'Cancelar',
    uploadTitle: 'Enviar progresso salvo',
    uploadDescription:
      '<p>Selecione um arquivo JSON com o progresso salvo para carregar seu progresso.</p><p><strong>Atenção:</strong> Isso vai excluir seu progresso atual no jogo! Considere <downloadLink>baixar seu progresso atual</downloadLink> antes!</p>',
    selectFile: 'Arquivo de progresso',
    invalidFile: 'Este não é um arquivo de progresso válido: {{error}}',
    load: 'Carregar arquivo selecionado',
  },
  rules: {
    gameRules: 'Regras do jogo',
    levels: 'níveis',
    tactics: 'táticas',
    locked: 'bloqueado',
    unlocked: 'desbloqueado',
    none: 'nenhum',
    relaxed: 'relaxado',
    regular: 'normal',
    help: '<p>As regras do jogo determinam se é permitido pular níveis e se o jogo verifica as provas para permitir apenas táticas e teoremas desbloqueados.</p><p>Observação: as táticas (ou teoremas) "desbloqueados" são determinados por duas coisas: o conjunto mínimo de táticas necessárias para resolver um nível, mais quaisquer táticas que você desbloqueou em outro nível. Ou seja, se você desbloquear <code>simp</code> em um nível, poderá usá-la daí em diante em qualquer nível.</p>',
  },
  landing: {
    title: 'Servidor de Jogos Lean',
    subtitle:
      'Um repositório de jogos de aprendizado para o assistente de provas <leanLink>Lean</leanLink> <i>(Lean 4)</i> e sua biblioteca matemática <mathlibLink>mathlib</mathlibLink>',
    games: {
      loading: 'Carregando jogos…',
      error: 'Não foi possível carregar os jogos.',
      none: 'Nenhum jogo disponível.',
      noneDev:
        'Jogos locais são as pastas ao lado deste repositório que contêm um jogo compilado, ou seja, um `.lake/gamedata/game.json`.',
    },
    tile: {
      prerequisites: 'Pré-requisitos',
      prerequisitesTitle: 'O que você deve saber antes de jogar este jogo.',
      worlds: 'Mundos',
      levels: 'Níveis',
      languages: 'Idiomas',
    },
    overload: {
      title: '⚠️ Servidor sobrecarregado',
      message:
        'O servidor está perto do limite de sua capacidade, por isso não é possível começar novos jogos no momento. Tente de novo em alguns minutos.',
      retry: 'Tentar de novo',
    },
    capacity: {
      title: 'Capacidade do servidor',
      description:
        'Como este servidor executa o Lean em máquinas da nossa universidade, ele tem capacidade limitada. Estimamos que nossa configuração suporte cerca de {{count}} jogos simultâneos.',
      players: 'Jogadores ativos: <strong>{{count}}</strong>',
      memory: 'RAM: <strong>{{value}} %</strong> usado.',
      cpu: 'CPU: <strong>{{value}} %</strong> usado.',
    },
    development: {
      title: 'Notas de desenvolvimento',
      description:
        'A maioria dos aspectos dos jogos e da infraestrutura ainda está em desenvolvimento. Fique à vontade para abrir uma <issueLink>Issue no GitHub</issueLink> sobre qualquer problema que você encontrar!',
    },
    newGames: {
      title: 'Adicionando novos jogos',
      template:
        'Se você está pensando em escrever seu próprio jogo, use o <skeletonLink>Repo GameSkeleton no GitHub</skeletonLink> como modelo e leia <docsLink>How to Create a Game</docsLink>, que também explica como carregar seu jogo no servidor e jogá-lo. Se tiver dúvidas, entre em contato conosco.',
      featured:
        'Os jogos em destaque nesta página são adicionados manualmente. Entre em contato e teremos prazer em adicionar o seu.',
    },
    funding: {
      title: 'Financiamento',
      description:
        'Este servidor é hospedado na Heinrich Heine University Düsseldorf. O software leangame foi desenvolvido como parte do projeto <adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>, financiado pelo programa <i>Freiraum 2022</i> da <i>Stiftung Innovation in der Hochschullehre</i>. A manutenção e o desenvolvimento contínuos contam com o generoso apoio da <i>Renaissance Philanthropy</i> por meio do <i>AI for Math Fund</i>.',
    },
  },
} as const
