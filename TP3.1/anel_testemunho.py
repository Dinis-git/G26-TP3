# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import time
    from z3 import (Bool, BoolVal, And, Or, Not, Implies, ForAll, If,
                    Solver, SolverFor, sat, is_true, substitute, simplify,
                    Function, BoolSort, Tactic)
    from z3.z3util import get_vars
    import pdr_lia                      # pdr_lia.py na mesma pasta
    _, _pdr_defs = pdr_lia.app.run()
    CFA, PDR = _pdr_defs["CFA"], _pdr_defs["PDR"]


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # TP3 — Exercício 1: Exclusão mútua num anel com testemunho

    Organização do notebook:

    0. **Representação do estado** e funções auxiliares
    1. **SFOTS** — `anel(N, regenerate)` (alínea 1)
    2. **k-indução** — `k_inducao(S, k)` e o contra-exemplo ao passo indutivo (alínea 2)
    3. **PDR** (via `sfots_para_cfa`) e **interpolantes** (`itp_mc`), verificados com `e_invariante` (alínea 3)
    4. **Regeneração** — insegurança e traço de erro com `bmc` (alínea 4)
    5. **Comparação** PDR / interpolantes / Spacer para N crescente (alínea 5)
    6. **Extra** — invariante escrito à mão e k-indução reforçada
    7. **Testes** automáticos contra uma pesquisa em largura
    8. **Conclusões**
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Correspondência com o enunciado

    O enunciado sugere nomes para os elementos obrigatórios. A tabela diz onde está cada um e,
    quando o nome ou a forma do resultado é diferente, qual é a diferença.

    | requisito | alínea | onde está | notas |
    |---|---|---|---|
    | **R1** SFOTS | 1 | `anel(N, regenerate=False)` (§1) | o parâmetro chama-se `regenerate` em vez de `regenera`; devolve `(X, X1, init, trans, erro)`, com `init`, `trans` e `erro` como **funções** sobre estados, para se poderem aplicar a qualquer cópia $X_0,\dots,X_k$ |
    | **R2** k-indução | 2 | `k_inducao(S, k, prop=None)` (§2) | devolve `{"base", "passo", "traco"}`; o traço tem $k+1$ estados quando o passo falha. `porque_inalcancavel` explica o contra-exemplo |
    | **R3** PDR | 3 | `sfots_para_cfa(S)` + `PDR` de `pdr_lia.py` (§3) | o `PDR` não foi reimplementado: é importado do `pdr_lia.py`; só se escreveu a tradução SFOTS → CFA e a tradução inversa `inv_para_bool` |
    | **R3** interpolantes | 3 | `itp_mc(S, k_max, maj_max)`, `majorante`, `interpolate` (§3) | devolve `("safe", inv, stats)` ou `("unsafe", (n, m), stats)`; o terceiro elemento são contadores usados na alínea 5 |
    | **R3** verificação | 3 | `e_invariante(S, inv)` (§3) | os três testes de insatisfazibilidade do enunciado, sem usar nenhum algoritmo |
    | **R4** BMC | 4 | `bmc(S, K)` (§4) | devolve `(traco, regras)`, com a regra e o processo de cada passo, ou `None`; `e_traco` confirma que o traço é do SFOTS |
    | **R5** comparação | 5 | `spacer(S)`, `n_nos(f)` e a tabela da §5 | tempo, iterações e tamanho do invariante, versão segura e com regeneração; há também uma tabela com o tempo de cada função principal para N crescente |
    | testes | — | §7 | BFS em Python puro como referência independente |
    | bónus | — | §6 | invariante à mão (`inv_mao`) e k-indução reforçada |

    ## Escolhas deixadas ao critério do aluno

    O enunciado deixa algumas decisões em aberto. Estas foram as tomadas, e porquê:

    * **Representação do SFOTS.** Um tuplo de dicionários e funções em vez de uma classe. Um
      estado é um dicionário `{"X0": [w0, c0, t0], ...}`; como `init`, `trans` e `erro` são funções
      que recebem estados, o mesmo código serve para o BMC, a k-indução, os interpolantes e o
      Spacer, sem `substitute` em todo o lado.
    * **Incremento de (n, m) nos interpolantes.** Por **diagonais** $n+m = k$. Assim o primeiro
      `unsafe` encontrado corresponde ao caminho de erro mais curto, e o teste de insegurança só se
      faz uma vez por diagonal (só depende de $n+m$).
    * **Limites.** `itp_mc`: `k_max = 10` diagonais e `maj_max = 20` iterações do majorante. PDR:
      `max_N = 20` frames e `max_passos = 5000` obrigações. Spacer: 120 s; cada chamada a
      `interpolate`: 60 s. Nenhum limite foi atingido nos casos testados (N ≤ 4); servem só para o
      notebook não ficar preso.
    * **Apresentação dos invariantes.** Em vez de imprimir fórmulas com centenas de nós, cada
      invariante é comparado com o invariante escrito à mão (§3, "O que dizem os invariantes").
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 0. Representação do estado

    Cada processo `i` tem três variáveis booleanas `w_i`, `c_i`, `t_i` (à espera, na secção
    crítica, tem o testemunho). Um **estado** do sistema é um dicionário com uma entrada por
    processo:

    ```
    X = {"X0": [w0, c0, t0], "X1": [w1, c1, t1], ...}
    ```

    `X["X2"][T]` é a variável `t2` (os índices `W, C, T = 0, 1, 2` dizem qual das três).

    * `estado(N, tag)` cria **uma cópia nova** das variáveis de todos os processos. A `tag` entra
      no nome (`w0_x3`, `c1'`, …), por isso cópias com tags diferentes são variáveis diferentes para o
      z3. É assim que se constroem traços X0, X1, …, Xk.
    * `vars_de(E)` dá a lista plana das variáveis de um estado.
    * `renomeia(f, De, Para)` troca numa fórmula as variáveis do estado `De` pelas de `Para`
      (por exemplo, passar `inv(X)` para `inv(X')`).
    * `e_sat(*fs)` diz se a conjunção das fórmulas é satisfazível.
    """)


@app.cell
def _():
    Vars = ["w", "c", "t"]
    W, C, T = 0, 1, 2

    def declare(i, tag=""):
        """Variáveis (w, c, t) do processo i."""
        return {f"X{i}": [Bool(f"{v}{i}{tag}") for v in Vars]}

    def estado(N, tag=""):
        """Uma cópia das variáveis de estado dos N processos."""
        X = {}
        for i in range(N):
            X.update(declare(i, tag))
        return X

    def vars_de(E):
        """Estado (dicionário) -> lista plana de variáveis."""
        return [v for k in E for v in E[k]]

    def renomeia(f, De, Para):
        """f[De -> Para]: troca as variáveis do estado De pelas do estado Para."""
        return substitute(f, *zip(vars_de(De), vars_de(Para)))

    def e_sat(*fs):
        """A conjunção das fórmulas é satisfazível?"""
        s = Solver()
        s.add(*fs)
        return s.check() == sat

    return C, T, Vars, W, e_sat, estado, renomeia, vars_de


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 1. O SFOTS — `anel(N, regenerate)`

    Devolve `(X, X1, init, trans, erro)`:

    * `X` e `X1` são o estado e o seu "clone" X';
    * `init`, `trans` e `erro` são **funções** que recebem estados. Assim podem ser aplicadas a
      qualquer cópia das variáveis, que é o que o BMC, a k-indução e os interpolantes precisam.

    **Estado inicial** (`init`): todos inativos (`¬w_i ∧ ¬c_i`), `t_0` e `¬t_i` para `i ≠ 0`.

    **Erro** (`erro`): dois processos na SC. Em vez de escrever todos os pares `c_i ∧ c_j`, o ciclo
    guarda em `p` a disjunção `c_0 ∨ … ∨ c_{i-1}` e junta o termo `c_i ∧ p` ("o processo i está
    na SC e algum anterior também").

    **Transição** (`trans`): disjunção, para cada processo `i`, das regras *pedir*, *entrar*,
    *sair* e *passar* (e *regenerar* se `regenerate=True`). Cada regra diz o que muda; a função
    `mantem(exceto)` obriga **todas as outras variáveis** a ficarem iguais em X', o que garante que
    só um processo se move. O sucessor no anel é `s = (i + 1) % N`.
    """)


@app.cell
def _(C, T, W, estado):
    def anel(N, regenerate=False):
        def init(X):
            # todos inativos (lAnd), só o processo 0 tem o testemunho (t0 e rAnd)
            lAnd = BoolVal(True)
            for i in range(N):
                lAnd = And(lAnd, And(Not(X[f'X{i}'][W]), Not(X[f'X{i}'][C])))
            rAnd = BoolVal(True)
            for i in range(1, N):
                rAnd = And(rAnd, Not(X[f'X{i}'][T]))
            return And(lAnd, X['X0'][T], rAnd)

        def erro(X):
            # p = c_0 ∨ … ∨ c_{i-1};  termo i = c_i ∧ p
            p = BoolVal(False)
            termos = []
            for i in range(N):
                xi = X[f'X{i}'][C]
                termos.append(And(xi, p))
                p = Or(p, xi)
            return Or(termos)

        def trans(X, X1):
            def mantem(exceto):
                # todas as variáveis fora de `exceto` ficam iguais
                return And([X1[f'X{i}'][v] == X[f'X{i}'][v]
                            for i in range(N) for v in (W, C, T)
                            if (i, v) not in exceto])
            regras = []
            for i in range(N):
                s = (i + 1) % N
                xi, xi1 = X[f'X{i}'], X1[f'X{i}']
                xs1 = X1[f'X{s}']

                pedir = And(Not(xi[W]), Not(xi[C]), xi1[W], mantem({(i, W)}))
                entrar = And(xi[W], xi[T], Not(xi1[W]), xi1[C], mantem({(i, W), (i, C)}))
                sair = And(xi[C], Not(xi1[C]), Not(xi1[T]), xs1[T],
                           mantem({(i, C), (i, T), (s, T)}))
                passar = And(Not(xi[W]), Not(xi[C]), xi[T], Not(xi1[T]), xs1[T],
                             mantem({(i, T), (s, T)}))
                regras += [pedir, entrar, sair, passar]

                if regenerate:
                    regras.append(And(xi[W], Not(xi[T]), xi1[T], mantem({(i, T)})))
            return Or(regras)

        X = estado(N)
        X1 = estado(N, "'")
        return X, X1, init, trans, erro

    return (anel,)


@app.cell
def _(anel, vars_de):
    S3 = anel(3)
    mo.md(f"""
    Exemplo com N = 3: {len(vars_de(S3[0]))} variáveis de estado
    (`{", ".join(str(v) for v in vars_de(S3[0]))}`).

    `I(X) = {simplify(S3[2](S3[0]))}`
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Auxiliares para mostrar traços

    Os algoritmos devolvem modelos do z3; estas funções passam-nos para valores concretos.

    * `le_estado(m, E)` lê do modelo `m` os valores do estado `E` como um tuplo de triplos
      `(w, c, t)`, um por processo.
    * `fixa(valores, E)` é o contrário: uma fórmula que obriga `E` a ter esses valores concretos.
    * `tabela_traco(traco, regras)` transforma um traço numa tabela, com uma coluna `w c t` por
      processo, o número de testemunhos e quem está na SC.
    """)


@app.cell
def _():
    def le_estado(m, E):
        """Valores do estado E no modelo m: tuplo (w, c, t) por processo."""
        return tuple(tuple(is_true(m.eval(E[f"X{i}"][k], model_completion=True)) for k in range(3))
                     for i in range(len(E)))

    def fixa(valores, E):
        """Fórmula que obriga o estado E a ter os valores concretos dados."""
        return And([E[f"X{i}"][k] == BoolVal(valores[i][k])
                    for i in range(len(valores)) for k in range(3)])

    def tabela_traco(traco, regras=None):
        """Traço -> linhas para mo.ui.table."""
        linhas = []
        for j, e in enumerate(traco):
            l = {"passo": j}
            if regras is not None:
                l["regra"] = "" if j == 0 else f"{regras[j - 1][0]} (P{regras[j - 1][1]})"
            for i, (w, c, t) in enumerate(e):
                l[f"P{i}  w c t"] = f"{int(w)} {int(c)} {int(t)}"
            l["testemunhos"] = sum(t for (_, _, t) in e)
            l["na SC"] = ",".join(f"P{i}" for i, (_, c, _) in enumerate(e) if c) or "-"
            linhas.append(l)
        return linhas

    return fixa, le_estado, tabela_traco


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. k-indução — `k_inducao(S, k, prop)`

    Prova a propriedade `prop` (por omissão $\neg\mathsf{E}$) em dois testes:

    * **Caso base**: a partir de I, nenhum dos k primeiros estados viola `prop`. Se for SAT há
      uma execução real que viola a propriedade.
    * **Passo indutivo**: k estados seguidos (ligados por T) que satisfazem `prop` não podem levar
      a um estado que a viola. Atenção: aqui o primeiro estado **não** tem de estar em I.

    Devolve um dicionário com o resultado dos dois testes e, se algum falhar, o traço (o
    contra-exemplo).

    `porque_inalcancavel(e)` explica porque é que um estado do contra-exemplo não aparece numa
    execução real: verifica as duas condições do invariante escrito à mão (secção 6), "um só
    testemunho" e "quem está na SC tem o testemunho".
    """)


@app.cell
def _(estado, le_estado):
    def k_inducao(S, k, prop=None):
        X, X1, init, trans, erro = S
        N = len(X)
        if prop is None:
            prop = lambda E: Not(erro(E))

        # caso base: k estados a partir de I, algum viola prop?
        st = [estado(N, f"_b{i}") for i in range(k)]
        s = Solver()
        s.add(init(st[0]), *[trans(st[i], st[i + 1]) for i in range(k - 1)],
              Or([Not(prop(e)) for e in st]))
        if s.check() == sat:
            return {"k": k, "base": "falha", "passo": "-",
                    "traco": [le_estado(s.model(), e) for e in st]}

        # passo: prop nos k primeiros, ¬prop no último
        st = [estado(N, f"_p{i}") for i in range(k + 1)]
        s = Solver()
        for i in range(k):
            s.add(prop(st[i]), trans(st[i], st[i + 1]))
        s.add(Not(prop(st[k])))
        if s.check() == sat:
            return {"k": k, "base": "ok", "passo": "falha",
                    "traco": [le_estado(s.model(), e) for e in st]}
        return {"k": k, "base": "ok", "passo": "ok", "traco": None}

    def porque_inalcancavel(e):
        razoes = []
        n_tokens = sum(t for (_, _, t) in e)
        if n_tokens != 1:
            razoes.append(f"tem {n_tokens} testemunhos")
        for i, (w, c, t) in enumerate(e):
            if c and not t:
                razoes.append(f"P{i} está na SC sem testemunho")
        return razoes

    return k_inducao, porque_inalcancavel


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Resultado para N = 3

    O caso base passa sempre (sem regeneração o sistema é seguro), mas o **passo indutivo falha**:
    """)


@app.cell
def _(anel, k_inducao):
    S_k = anel(3)
    res_k = [k_inducao(S_k, k) for k in range(1, 6)]
    mo.ui.table([{"k": r["k"], "caso base": r["base"], "passo indutivo": r["passo"]} for r in res_k],
                selection=None)
    return (res_k,)


@app.cell
def _(porque_inalcancavel, res_k, tabela_traco):
    cex = res_k[1]["traco"]          # contra-exemplo ao passo indutivo com k = 2
    _razoes = porque_inalcancavel(cex[0])
    mo.vstack([
        mo.md("**Contra-exemplo ao passo indutivo para k = 2** (3 estados, o último é de erro):"),
        mo.ui.table(tabela_traco(cex), selection=None),
        mo.md(f"""
    O primeiro estado do traço **não é acessível** a partir de I: {"; ".join(_razoes) or "-"}.

    Os dois primeiros estados satisfazem $\\neg\\mathsf{{E}}$ (só há um processo na SC), por isso a
    k-indução aceita-os como hipótese, mas nunca aparecem numa execução real. A partir do estado
    inicial há sempre **exatamente um** testemunho (nenhuma regra o cria, só o passam), e só entra
    na SC quem tem o testemunho. A k-indução não sabe isto, porque só olha para $\\neg\\mathsf{{E}}$.

    Aumentar k não resolve: com dois testemunhos o sistema pode andar em ciclo tantos passos quantos
    quisermos antes de chegar ao erro, por isso o passo falha para **qualquer** k. É preciso
    reforçar a propriedade (secção 6) ou usar um algoritmo que descubra o invariante sozinho.
    """),
    ])


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. PDR e interpolantes

    ### Verificação independente — `e_invariante(S, inv)`

    Os dois algoritmos desta secção devolvem um invariante. Esta função verifica-o sem usar nenhum
    deles, com três testes de insatisfazibilidade:

    1. $\mathsf{I}\land\neg\mathsf{inv}$ — o invariante contém os estados iniciais;
    2. $\mathsf{inv}\land\mathsf{T}\land\neg\mathsf{inv}'$ — é fechado pela transição (indutivo);
    3. $\mathsf{inv}\land\mathsf{E}$ — não toca o erro.
    """)


@app.cell
def _(e_sat, renomeia):
    def e_invariante(S, inv):
        X, X1, init, trans, erro = S
        return (not e_sat(init(X), Not(inv)) and
                not e_sat(inv, trans(X, X1), Not(renomeia(inv, X, X1))) and
                not e_sat(inv, erro(X)))

    return (e_invariante,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Tradução para o `pdr_lia.py` — `sfots_para_cfa(S)`

    O `PDR` do repositório só aceita variáveis `Int` e um CFA (grafo de locais com uma relação
    $\tau(\mathsf{X},\mathsf{X}')$ por ramo).

    * Cada booleano `b` passa a um inteiro `n` com `b ≡ (n == 1)`. A tradução é feita com
      `substitute` sobre as fórmulas que já tínhamos, por isso não há regras reescritas à mão.
    * O domínio `0 ≤ n' ≤ 1` é imposto nos ramos que escrevem valores novos em X'
      (`system → do` e `do → do`). No ramo `do → error`, X' = X.
    * O CFA tem um só local de trabalho:

    ```
    system --I(X')--> do --T(X,X')--> do --E(X)--> error
    ```

    No ramo inicial usa-se `init(X1)` porque o estado que chega a `do` é X'.

    `inv_para_bool` faz a tradução inversa do invariante (`n ↦ If(b, 1, 0)`), para o verificar
    com `e_invariante` no SFOTS original.

    **Porque é que a tradução é correta.** Os estados de `do` são exatamente os vetores de
    inteiros em $\{0,1\}^{3N}$, e cada um corresponde a um único estado booleano:

    * o ramo `system → do` só deixa entrar estados com $\mathsf{I}$ e domínio $\{0,1\}$;
    * o ramo `do → do` exige $\mathsf{T}$ (traduzida) e domínio $\{0,1\}$ em X', por isso nunca
      aparece em `do` um inteiro como 2 ou −1. Sem esta restrição, `n == 1` seria falso para
      `n = 2`, e o PDR veria estados que não existem no SFOTS;
    * o ramo `do → error` é a guarda $\mathsf{E}$ e não muda o estado.

    Logo, `error` é alcançável no CFA se e só se $\mathsf{E}$ é alcançável no SFOTS: `sat`
    (as CHCs têm modelo) quer dizer **seguro** e `unsat` quer dizer **inseguro**. O modelo
    $P_{\mathsf{do}}$ encontrado pelo PDR, traduzido de volta, é um invariante do SFOTS, e isso
    é confirmado com `e_invariante`.
    """)


@app.cell
def _(C, T, Vars, W):
    def sfots_para_cfa(S, nome="anel"):
        X, X1, init, trans, erro = S
        N = len(X)
        nomes = [f"{v}{i}" for i in range(N) for v in Vars]          # w0 c0 t0 w1 ...
        bX  = [X[f"X{i}"][j]  for i in range(N) for j in (W, C, T)]
        bX1 = [X1[f"X{i}"][j] for i in range(N) for j in (W, C, T)]

        cfa = CFA(nomes, {}, nome)                                   # cria Int(n) e Int(n')
        iX, iX1 = cfa.X, cfa.Xp
        # b ↦ (n == 1), tanto em X como em X'
        sub = [(b, n == 1) for b, n in zip(bX, iX)] + [(b, n == 1) for b, n in zip(bX1, iX1)]
        para_int = lambda f: substitute(f, *sub)
        dom1 = And([And(0 <= n, n <= 1) for n in iX1])              # domínio de X'

        cfa.ramos = {
            ("system", "do"): And(para_int(init(X1)), dom1),        # X' é estado inicial
            ("do", "do"):     And(para_int(trans(X, X1)), dom1),    # um passo de T
            ("do", "error"):  And(para_int(erro(X)),                # guarda E, X' = X
                                  *[a == b for a, b in zip(iX1, iX)]),
        }
        cfa.locais = sorted({l for e in cfa.ramos for l in e},
                            key=lambda l: (l != cfa.init, l == cfa.error))
        return cfa

    def inv_para_bool(S, cfa, f):
        X = S[0]
        bX = [X[f"X{i}"][j] for i in range(len(X)) for j in (W, C, T)]
        return substitute(f, *[(n, If(b, 1, 0)) for n, b in zip(cfa.X, bX)])

    return inv_para_bool, sfots_para_cfa


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Interpolantes — os dois lados: `frente` e `tras`

    O algoritmo de interpolantes compara o que se alcança **a partir de I** com o que **chega a
    E**:

    * `frente(S, n)` = $R_n \equiv \mathsf{I}(X_0)\land\mathsf{T}(X_0,X_1)\land\dots\land\mathsf{T}(X_{n-1},X_n)$,
      execuções de n passos a partir de I;
    * `tras(S, m)` = $U_m \equiv \mathsf{E}(Y_0)\land\mathsf{T}(Y_1,Y_0)\land\dots\land\mathsf{T}(Y_m,Y_{m-1})$,
      caminhos de m passos que acabam no erro. Os argumentos de `trans` estão trocados porque
      $Y_{j+1}$ é um **predecessor** de $Y_j$ (anda-se para trás a partir do erro).

    As duas devolvem a fórmula e a lista de estados; o último ($X_n$ ou $Y_m$) é o que se liga ao
    outro lado.
    """)


@app.cell
def _(estado):
    def frente(S, n, tag="_x"):
        X, X1, init, trans, erro = S
        estados = [estado(len(X), f"{tag}{i}") for i in range(n + 1)]
        f = [init(estados[0])]
        for i in range(n):
            f.append(trans(estados[i], estados[i + 1]))
        return And(f), estados

    def tras(S, m, tag="_y"):
        X, X1, init, trans, erro = S
        estados = [estado(len(X), f"{tag}{j}") for j in range(m + 1)]
        f = [erro(estados[0])]
        for j in range(m):
            f.append(trans(estados[j + 1], estados[j]))   # Y_{j+1} é predecessor de Y_j
        return And(f), estados

    return frente, tras


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Cálculo do interpolante — `interpolate(A, B, partilhadas)`

    Se $A\land B$ é insatisfazível, um **interpolante** é uma fórmula C só nas variáveis
    partilhadas com $A\to C$ e $C\land B$ insatisfazível.

    Calcula-se com CHCs: declara-se um predicado desconhecido `P` sobre as variáveis partilhadas
    e pede-se ao **Spacer** (`SolverFor("HORN")`) que satisfaça

    $$A \to P \qquad P\land B\to\mathtt{False}$$

    Se responder `sat`, o modelo de `P` é o interpolante; senão devolve `None`.

    O interpolante pode vir com quantificadores. Como vai ser reutilizado noutras chamadas ao
    Spacer (que então responde muitas vezes `unknown`), `sem_quantificadores` elimina-os com
    `Tactic('qe')` (o domínio é finito).
    """)


@app.cell
def _():
    def interpolate(A, B, partilhadas, timeout_ms=60_000):
        P = Function("P_itp", *[v.sort() for v in partilhadas], BoolSort())
        s = SolverFor("HORN")
        s.set("timeout", timeout_ms)
        s.add(ForAll(get_vars(A), Implies(A, P(*partilhadas))))
        varsB = get_vars(B) + [v for v in partilhadas if not any(v.eq(u) for u in get_vars(B))]
        s.add(ForAll(varsB, Implies(And(P(*partilhadas), B), False)))
        if s.check() != sat:
            return None
        return s.model().eval(P(*partilhadas))

    def sem_quantificadores(f):
        return simplify(Tactic("qe")(f).as_expr())

    return interpolate, sem_quantificadores


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Rotina do majorante — `majorante(S, C, m, maj_max, stats)`

    Recebe um interpolante C e tenta alargá-lo até ser um invariante. Começa com
    $\mathsf{Inv} = \mathsf{I}\lor C$ (para n > 0, C pode não conter os estados iniciais) e repete:

    1. se $\mathsf{Inv}\land\mathsf{T}\land\neg\mathsf{Inv}'$ é UNSAT, Inv é **indutivo**:
       devolve-o;
    2. se $\mathsf{Inv}\land\mathsf{T}\land U_m(X')$ é SAT, os sucessores de Inv já chegam ao erro
       em m passos e alargar não adianta: **desiste** (`None`);
    3. senão calcula o interpolante C' entre $\mathsf{Inv}\land\mathsf{T}$ e $U_m(X')$ e faz
       $\mathsf{Inv} := \mathsf{Inv}\lor C'$.

    Inv só cresce e o domínio é finito, por isso acaba sempre; `maj_max` é só um limite de
    segurança. `stats["majorante"]` conta as iterações (para a tabela da alínea 5).
    """)


@app.cell
def _(e_sat, interpolate, renomeia, sem_quantificadores, tras, vars_de):
    def majorante(S, C, m, maj_max, stats):
        X, X1, init, trans, erro = S
        Inv = Or(init(X), C)
        U, Ys = tras(S, m)
        U1 = renomeia(U, Ys[m], X1)                         # U_m(X')
        for _ in range(maj_max):
            stats["majorante"] += 1
            # 1. já é indutivo?
            if not e_sat(Inv, trans(X, X1), Not(renomeia(Inv, X, X1))):
                return Inv
            # 2. os sucessores de Inv chegam ao erro em m passos?
            A = And(Inv, trans(X, X1))
            if e_sat(A, U1):
                return None
            # 3. alargar com o interpolante dos sucessores
            C1 = interpolate(A, U1, vars_de(X1))
            if C1 is None:
                return None
            Inv = Or(Inv, renomeia(sem_quantificadores(C1), X1, X))
        return None

    return (majorante,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### O algoritmo — `itp_mc(S, k_max, maj_max)`

    Percorre os pares (n, m) **por diagonais** n + m = k = 0, 1, 2, …:

    * no início de cada diagonal testa se $R_k\land\mathsf{E}(X_k)$ é satisfazível. Se for, há um
      caminho de I a E com k passos: devolve `("unsafe", (k, 0))`. Basta um teste por diagonal
      porque a resposta só depende de n + m;
    * senão, para cada (n, m) da diagonal calcula o interpolante C entre $R_n$ e $U_m$ (com
      $Y_m$ renomeado para $X_n$, para as duas fórmulas partilharem as mesmas variáveis) e chama o
      majorante. Se este devolver um invariante, devolve `("safe", inv)`.

    Percorrer por diagonais garante que o primeiro `unsafe` é o caminho mais curto (o mesmo
    comprimento do `bmc`). `stats["pares"]` conta os pares experimentados.
    """)


@app.cell
def _(
    e_sat,
    frente,
    interpolate,
    majorante,
    renomeia,
    sem_quantificadores,
    tras,
    vars_de,
):
    def itp_mc(S, k_max=10, maj_max=20):
        X, X1, init, trans, erro = S
        stats = {"pares": 0, "majorante": 0}
        for k in range(k_max + 1):
            # teste de insegurança, uma vez por diagonal: R_k ∧ E(X_k)
            R, Xs = frente(S, k)
            if e_sat(R, erro(Xs[k])):
                return "unsafe", (k, 0), stats
            # tentar invariante em cada divisão (n, m) da diagonal
            for n in range(k + 1):
                m = k - n
                stats["pares"] += 1
                R, Xs = frente(S, n)
                U, Ys = tras(S, m)
                U = renomeia(U, Ys[m], Xs[n])               # partilhadas = Xs[n]
                C = interpolate(R, U, vars_de(Xs[n]))
                if C is None:
                    continue
                C = renomeia(sem_quantificadores(C), Xs[n], X)
                inv = majorante(S, C, m, maj_max, stats)
                if inv is not None:
                    return "safe", simplify(inv), stats
        return "unknown", None, stats

    return (itp_mc,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Resultado para N = 3 (sem regeneração)

    Os dois algoritmos correm sobre o mesmo SFOTS e os dois invariantes são verificados com
    `e_invariante`. (`sat` no PDR quer dizer que as CHC's têm modelo, isto é, o sistema é
    **seguro**.)
    """)


@app.cell
def _(anel, e_invariante, inv_para_bool, itp_mc, sfots_para_cfa):
    S_seg = anel(3)

    # PDR
    _cfa = sfots_para_cfa(S_seg)
    _t0 = time.time()
    pdr3 = PDR(_cfa, max_N=20, max_passos=5000)
    res_pdr3, w_pdr3 = pdr3.resolve()
    t_pdr3 = time.time() - _t0
    inv_pdr3 = inv_para_bool(S_seg, _cfa, w_pdr3["do"]) if res_pdr3 == "sat" else None

    # interpolantes
    _t0 = time.time()
    res_itp3, inv_itp3, st_itp3 = itp_mc(S_seg)
    t_itp3 = time.time() - _t0

    mo.md(f"""
    | algoritmo | resultado | tempo | iterações | `e_invariante` |
    |---|---|---|---|---|
    | PDR | {res_pdr3} | {t_pdr3:.1f} s | {pdr3.N} frames, {sum(len(v) for v in pdr3.lemas.values())} lemas | {e_invariante(S_seg, inv_pdr3) if inv_pdr3 is not None else "-"} |
    | interpolantes | {res_itp3} | {t_itp3:.1f} s | {st_itp3["pares"]} par(es), {st_itp3["majorante"]} it. do majorante | {e_invariante(S_seg, inv_itp3) if inv_itp3 is not None else "-"} |
    """)
    return S_seg, inv_itp3, inv_pdr3, pdr3


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### O que dizem os invariantes

    São fórmulas grandes, por isso em vez de as imprimir comparo-as com o invariante escrito à mão
    (secção 6), "um só testemunho e quem está na SC tem o testemunho". Se o invariante encontrado
    não o implicar, mostra-se um estado que ele aceita e o invariante à mão não.
    """)


@app.cell
def _(S_seg, inv_itp3, inv_mao, inv_pdr3, le_estado, pdr3, tabela_traco):
    _mao = inv_mao(S_seg)

    def compara(nome, inv):
        s = Solver()
        s.add(inv, Not(_mao))
        if s.check() != sat:
            return (f"* **{nome}**: implica o invariante à mão (só aceita estados com um "
                    f"testemunho, e quem está na SC tem-no)."), None
        exemplo = le_estado(s.model(), S_seg[0])
        return (f"* **{nome}**: é mais fraco que o invariante à mão. Aceita, por exemplo, o estado "
                f"abaixo, que é inalcançável mas inofensivo (nunca leva ao erro), por isso o "
                f"algoritmo não precisou de o excluir."), exemplo

    _txt_pdr, _ex_pdr = compara("PDR", inv_pdr3)
    _txt_itp, _ex_itp = compara("Interpolantes", inv_itp3)
    _ultimo = max(k for _, k in pdr3.lemas["do"])
    _lemas = [str(simplify(Not(And(c) if len(c) > 1 else c[0]))) for c, k in pdr3.lemas["do"]
              if k >= _ultimo and c]

    _partes = [mo.md(_txt_pdr)]
    if _ex_pdr is not None:
        _partes.append(mo.ui.table(tabela_traco([_ex_pdr]), selection=None))
    _partes.append(mo.md(_txt_itp))
    if _ex_itp is not None:
        _partes.append(mo.ui.table(tabela_traco([_ex_itp]), selection=None))
    _partes.append(mo.md(f"Os dois passam no `e_invariante`, por isso ambos provam a segurança. "
                         f"Alguns lemas do PDR no último frame (`¬cubo`, sobre os inteiros; "
                         f"{len(_lemas)} no total):"))
    _partes.append(mo.md("```\n" + "\n\n".join(_lemas[:3]) + "\n```"))
    mo.vstack(_partes)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Conclusão da alínea 3

    * Os **dois algoritmos provam a segurança** do anel sem regeneração, e os dois invariantes
      passam nos três testes do `e_invariante`, que não depende de nenhum deles.
    * Ao contrário da k-indução, não foi preciso dar nenhuma pista: o invariante foi **descoberto**
      pelos algoritmos. O PDR constrói-o lema a lema (cada lema exclui um cubo de estados que
      levaria ao erro); os interpolantes generalizam a partir do primeiro par $(0,0)$, e o
      majorante alarga essa fórmula até ficar fechada pela transição.
    * Os invariantes encontrados não têm de ser iguais ao invariante "natural" ("um só
      testemunho"). Basta-lhes excluir os estados que **chegam ao erro**; estados inalcançáveis
      mas inofensivos podem ficar lá dentro. É por isso que as fórmulas são grandes e pouco
      legíveis, embora estejam corretas.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Variante com regeneração

    Com a regra *regenerar* (`w_i ∧ ¬t_i → t_i' = True`) um processo à espera pode criar um
    segundo testemunho, e então dois processos podem entrar na SC.

    ### BMC — `bmc(S, K)`

    Para k = 0, 1, …, K testa se $R_k\land\mathsf{E}(X_k)$ é satisfazível. Como os k vão
    crescendo, o primeiro traço encontrado é o **mais curto**. Devolve o traço e, para cada passo,
    a regra e o processo que se moveram, ou `None` se não houver traço.

    * `identifica_regra(e, f)` descobre a regra: o modelo só tem valores das variáveis (as regras
      são disjunções dentro de `trans`), por isso calcula em Python o estado que cada regra dava a
      partir de `e` e vê qual coincide com `f`.
    * `e_traco(S, traco)` confirma que o traço é mesmo do SFOTS: começa em I, cada passo
      satisfaz T e o último estado é de erro.
    """)


@app.cell
def _(e_sat, fixa, frente, le_estado):
    def identifica_regra(e, f):
        N = len(e)
        for i in range(N):
            s = (i + 1) % N

            def com(alt):
                novo = [list(p) for p in e]
                for (j, k), v in alt.items():
                    novo[j][k] = v
                return tuple(tuple(p) for p in novo)

            w, c, t = e[i]
            candidatos = []
            if not w and not c:
                candidatos.append(("pedir", com({(i, 0): True})))
            if w and t:
                candidatos.append(("entrar", com({(i, 0): False, (i, 1): True})))
            if c:
                candidatos.append(("sair", com({(i, 1): False, (i, 2): False, (s, 2): True})))
            if not w and not c and t:
                candidatos.append(("passar", com({(i, 2): False, (s, 2): True})))
            if w and not t:
                candidatos.append(("regenerar", com({(i, 2): True})))
            for nome, g in candidatos:
                if g == f:
                    return nome, i
        return "?", -1

    def bmc(S, K):
        X, X1, init, trans, erro = S
        for k in range(K + 1):
            R, Xs = frente(S, k, tag="_bmc")
            s = Solver()
            s.add(R, erro(Xs[k]))
            if s.check() == sat:
                traco = [le_estado(s.model(), E) for E in Xs]
                regras = [identifica_regra(traco[j], traco[j + 1]) for j in range(k)]
                return traco, regras
        return None

    def e_traco(S, traco):
        X, X1, init, trans, erro = S
        if not e_sat(fixa(traco[0], X), init(X)):
            return False
        for a, b in zip(traco, traco[1:]):
            if not e_sat(fixa(a, X), fixa(b, X1), trans(X, X1)):
                return False
        return e_sat(fixa(traco[-1], X), erro(X))

    return bmc, e_traco


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Resultado para N = 3 com regeneração

    Os dois algoritmos da alínea 3 têm de detetar a insegurança, e o BMC dá o traço:
    """)


@app.cell
def _(anel, bmc, e_traco, itp_mc, sfots_para_cfa, tabela_traco):
    S_reg = anel(3, True)

    _p = PDR(sfots_para_cfa(S_reg), max_N=20, max_passos=5000)
    res_pdr_reg, cam_pdr_reg = _p.resolve()
    res_itp_reg, nm_itp_reg, _ = itp_mc(S_reg)
    traco_reg, regras_reg = bmc(S_reg, 10)

    def explica_traco(regras):
        j, (_, i) = next((j, r) for j, r in enumerate(regras) if r[0] == "regenerar")
        dentro = [f"P{p}" for (nome, p) in regras if nome == "entrar"]
        return (f"No passo {j + 1} o processo P{i}, à espera e sem testemunho, **regenera** um. "
                f"A partir daí há dois testemunhos e {' e '.join(dentro)} entram ambos na SC.")

    mo.vstack([
        mo.md(f"""
    * PDR: **{res_pdr_reg}** (caminho no CFA: `{" → ".join(cam_pdr_reg) if cam_pdr_reg else "-"}`)
    * interpolantes: **{res_itp_reg}**, detetado no par (n, m) = {nm_itp_reg}
    * BMC: traço com **{len(regras_reg)} transições**; é um traço válido do SFOTS: **{e_traco(S_reg, traco_reg)}**
        """),
        mo.ui.table(tabela_traco(traco_reg, regras_reg), selection=None),
        mo.md(explica_traco(regras_reg)),
    ])


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Conclusão da alínea 4

    * Com a regra *regenerar*, **os dois algoritmos da alínea 3 detetam a insegurança**: o PDR
      responde `unsat` (as CHCs não têm modelo, isto é, `error` é alcançável) e devolve o caminho
      no CFA; o `itp_mc` encontra $R_k\land\mathsf{E}(X_k)$ satisfazível na diagonal $k = 5$ e
      devolve o par $(n,m) = (5,0)$.
    * O BMC dá o traço mais curto: **5 transições**, o mesmo comprimento em que o `itp_mc` deteta
      o erro, e o mesmo que a pesquisa em largura da §7 encontra. O comprimento não depende de N
      (é sempre 5): o processo 0 pede e entra com o testemunho inicial (2 passos), e outro
      processo pede, regenera e entra (3 passos).
    * A regra quebra exatamente o facto em que o argumento informal se apoia ("nenhuma regra cria
      testemunhos"). Com dois testemunhos, a condição "quem está na SC tem o testemunho" continua
      a valer, mas já não impede dois processos na SC.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 5. Comparação para N crescente

    ### Spacer — `spacer(S)`

    Para comparar, o mesmo problema é dado diretamente ao Spacer como CHCs, com um predicado
    desconhecido `Inv`:

    $$\mathsf{I}\to\mathsf{Inv}\qquad \mathsf{Inv}\land\mathsf{T}\to\mathsf{Inv}'\qquad
    \mathsf{Inv}\land\mathsf{E}\to\mathtt{False}$$

    `sat` = existe `Inv` (seguro, e devolve-o); `unsat` = o erro é alcançável. As "iterações" do
    Spacer são o nível máximo que atingiu (`SPACER max depth`).

    `n_nos(f)` mede o tamanho de um invariante: o número de sub-termos distintos da fórmula.
    """)


@app.cell
def _(vars_de):
    def spacer(S, timeout_ms=120_000):
        X, X1, init, trans, erro = S
        xs, x1s = vars_de(X), vars_de(X1)
        Inv = Function("Inv", *[BoolSort()] * len(xs), BoolSort())
        s = SolverFor("HORN")
        s.set("timeout", timeout_ms)
        s.add(ForAll(xs, Implies(init(X), Inv(*xs))))
        s.add(ForAll(xs + x1s, Implies(And(Inv(*xs), trans(X, X1)), Inv(*x1s))))
        s.add(ForAll(xs, Implies(And(Inv(*xs), erro(X)), False)))
        r = s.check()
        est = s.statistics()
        nivel = est.get_key_value("SPACER max depth") if "SPACER max depth" in est.keys() else None
        inv = simplify(s.model().eval(Inv(*xs))) if r == sat else None
        return str(r), inv, nivel

    def n_nos(f):
        vistos, pilha = set(), [f]
        while pilha:
            g = pilha.pop()
            if g.get_id() in vistos:
                continue
            vistos.add(g.get_id())
            pilha.extend(g.children())
        return len(vistos)

    return n_nos, spacer


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Tabela

    Para cada N e cada variante corre-se o PDR, os interpolantes e o Spacer. Colunas:

    * **iterações** — frames do PDR; pares (n, m) e iterações do majorante no `itp_mc`; nível
      máximo no Spacer;
    * **tamanho** — nº de lemas (PDR) ou nº de sub-termos do invariante (interpolantes, Spacer);
      no caso inseguro dos interpolantes mostra-se o par (n, m).

    Demora alguns minutos, por isso só corre quando se carrega no botão.
    """)


@app.cell
def _():
    Ns_ui = mo.ui.multiselect(["2", "3", "4"], value=["2", "3"], label="valores de N")
    botao_tabela = mo.ui.run_button(label="Correr comparação")
    mo.hstack([Ns_ui, botao_tabela], justify="start")
    return Ns_ui, botao_tabela


@app.cell
def _(
    Ns_ui,
    anel,
    botao_tabela,
    e_invariante,
    inv_para_bool,
    itp_mc,
    n_nos,
    sfots_para_cfa,
    spacer,
):
    mo.stop(not botao_tabela.value, mo.md("_Carrega no botão para correr a comparação._"))

    def _resultado(r, seguro):
        return "unknown" if r == "unknown" else ("seguro" if seguro else "inseguro")

    linhas = []
    for _N in sorted(int(n) for n in Ns_ui.value):
        for _reg in (False, True):
            _S = anel(_N, _reg)
            _var = "regenera" if _reg else "normal"

            # PDR
            _cfa = sfots_para_cfa(_S)
            _t0 = time.time()
            _p = PDR(_cfa, max_N=20, max_passos=5000)
            _r, _w = _p.resolve()
            _dt = time.time() - _t0
            _inv = inv_para_bool(_S, _cfa, _w["do"]) if _r == "sat" else None
            linhas.append({"N": _N, "variante": _var, "algoritmo": "PDR",
                           "resultado": _resultado(_r, _r == "sat"),
                           "tempo (s)": round(_dt, 2), "iterações": f"{_p.N} frames",
                           "tamanho": f"{sum(len(v) for v in _p.lemas.values())} lemas" if _inv is not None else "-",
                           "e_invariante": e_invariante(_S, _inv) if _inv is not None else "-"})

            # interpolantes
            _t0 = time.time()
            _r, _w, _st = itp_mc(_S)
            _dt = time.time() - _t0
            linhas.append({"N": _N, "variante": _var, "algoritmo": "interpolantes",
                           "resultado": _resultado(_r, _r == "safe"),
                           "tempo (s)": round(_dt, 2),
                           "iterações": f"{_st['pares']} pares, {_st['majorante']} maj.",
                           "tamanho": f"{n_nos(_w)} nós" if _r == "safe" else f"(n,m) = {_w}",
                           "e_invariante": e_invariante(_S, _w) if _r == "safe" else "-"})

            # Spacer
            _t0 = time.time()
            _r, _w, _nivel = spacer(_S)
            _dt = time.time() - _t0
            linhas.append({"N": _N, "variante": _var, "algoritmo": "Spacer",
                           "resultado": _resultado(_r, _r == "sat"),
                           "tempo (s)": round(_dt, 2), "iterações": f"nível {_nivel}",
                           "tamanho": f"{n_nos(_w)} nós" if _w is not None else "-",
                           "e_invariante": e_invariante(_S, _w) if _w is not None else "-"})

    # os três algoritmos concordam?
    _grupos = {}
    for _l in linhas:
        _grupos.setdefault((_l["N"], _l["variante"]), set()).add(_l["resultado"])
    concordam = all(len(g) == 1 for g in _grupos.values())

    mo.vstack([
        mo.ui.table(linhas, selection=None, page_size=30),
        mo.md(f"Os três algoritmos concordam em todos os casos: **{concordam}**"),
    ])


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Tempo de execução das funções principais para N crescente

    A tabela anterior compara os três algoritmos de verificação. Esta mede **cada função
    principal** do notebook, para ver como cresce o custo com N:

    | função | o que se mede |
    |---|---|
    | `anel(N)` | construção do SFOTS (só cria fórmulas, não chama o solver) |
    | `k_inducao(S, 2)` | caso base + passo indutivo com k = 2 (o passo falha) |
    | `k_inducao` reforçada | k = 1 com a propriedade $\neg\mathsf{E}\land\mathsf{inv\_mao}$ (passa) |
    | `e_invariante(S, inv_mao)` | os três testes de insatisfazibilidade |
    | `bmc(S_reg, 10)` | procura do traço de erro na variante com regeneração |
    | `spacer(S)` | Spacer, versão segura e com regeneração |
    | `itp_mc(S)` | interpolantes + majorante, versão segura e com regeneração |
    | `PDR(...).resolve()` | PDR do `pdr_lia.py` (inclui `sfots_para_cfa`), versão segura e com regeneração |

    O PDR e os interpolantes passam dos 10 minutos a partir de N = 4, por isso só são medidos se
    se marcar a caixa. Os tempos são de relógio (`time.perf_counter`), numa só execução.
    """)


@app.cell
def _():
    Ns_t = mo.ui.multiselect([str(n) for n in range(2, 8)], value=["2", "3", "4", "5"],
                             label="valores de N")
    lentos_t = mo.ui.checkbox(value=False, label="incluir PDR e interpolantes")
    botao_t = mo.ui.run_button(label="Medir tempos")
    mo.hstack([Ns_t, lentos_t, botao_t], justify="start")
    return Ns_t, botao_t, lentos_t


@app.cell
def _(
    Ns_t,
    anel,
    bmc,
    botao_t,
    e_invariante,
    inv_mao,
    inv_mao_sobre,
    itp_mc,
    k_inducao,
    lentos_t,
    sfots_para_cfa,
    spacer,
):
    mo.stop(not botao_t.value, mo.md("_Carrega no botão para medir os tempos._"))

    def _mede(f):
        _t0 = time.perf_counter()
        _r = f()
        return _r, time.perf_counter() - _t0

    _medidas = []        # (função, variante, N, segundos, resultado)
    _Ns = sorted(int(n) for n in Ns_t.value)
    for _N in _Ns:
        _S, _t = _mede(lambda: anel(_N))
        _medidas.append(("anel", "normal", _N, _t, "-"))
        _Sr = anel(_N, True)

        _r, _t = _mede(lambda: k_inducao(_S, 2))
        _medidas.append(("k_inducao (k=2)", "normal", _N, _t, f"passo {_r['passo']}"))
        _prop = lambda E, S=_S: And(Not(S[4](E)), inv_mao_sobre(S, E))
        _r, _t = _mede(lambda: k_inducao(_S, 1, prop=_prop))
        _medidas.append(("k_inducao reforçada (k=1)", "normal", _N, _t, f"passo {_r['passo']}"))

        _inv = inv_mao(_S)
        _r, _t = _mede(lambda: e_invariante(_S, _inv))
        _medidas.append(("e_invariante(inv_mao)", "normal", _N, _t, str(_r)))

        _r, _t = _mede(lambda: bmc(_Sr, 10))
        _medidas.append(("bmc (K=10)", "regenera", _N, _t,
                         f"{len(_r[1])} transições" if _r else "sem traço"))

        for _var, _SS in (("normal", _S), ("regenera", _Sr)):
            _r, _t = _mede(lambda: spacer(_SS))
            _medidas.append(("spacer", _var, _N, _t, _r[0]))
            if lentos_t.value:
                _r, _t = _mede(lambda: itp_mc(_SS))
                _medidas.append(("itp_mc", _var, _N, _t, _r[0]))
                _r, _t = _mede(lambda: PDR(sfots_para_cfa(_SS), max_N=20, max_passos=5000).resolve())
                _medidas.append(("PDR", _var, _N, _t, _r[0]))

    # uma linha por (função, variante), uma coluna por N
    _tab = {}
    for _f, _var, _N, _t, _res in _medidas:
        _l = _tab.setdefault((_f, _var), {"função": _f, "variante": _var})
        _l[f"N={_N} (s)"] = round(_t, 4) if _t < 1 else round(_t, 1)
        _l["resultado"] = _res
    mo.vstack([
        mo.md("**Tempo (segundos) de cada função principal**"),
        mo.ui.table(list(_tab.values()), selection=None, page_size=30),
    ])


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Observações

    **Tempo de cada função principal** (segundos, uma execução, máquina Linux com 2 núcleos;
    "—" = não medido, demasiado lento). Pode ser reproduzido com o botão "Medir tempos" acima.

    | função | variante | N = 2 | N = 3 | N = 4 | N = 5 | N = 6 |
    |---|---|---|---|---|---|---|
    | `anel` | — | < 0,001 | < 0,001 | < 0,001 | < 0,001 | < 0,001 |
    | `k_inducao` (k = 2) | normal | 0,007 | 0,010 | 0,016 | 0,021 | 0,029 |
    | `e_invariante(inv_mao)` | normal | 0,004 | 0,005 | 0,009 | 0,011 | 0,014 |
    | `bmc` (K = 10) | regenera | 0,026 | 0,048 | 0,094 | 0,106 | 0,149 |
    | `spacer` | normal | 0,015 | 0,09 | 0,18 | 0,34 | 0,83 |
    | `spacer` | regenera | 0,029 | 0,17 | 0,15 | 0,39 | 0,63 |
    | `itp_mc` | normal | 0,28 | 2,3 | 14,6 | — | — |
    | `itp_mc` | regenera | 16,7 | 74,4 | 219 | — | — |
    | `PDR` | normal | 0,8 | 9,0 | 159 | — | — |
    | `PDR` | regenera | 1,3 | 10,9 | 250 | — | — |

    Iterações nos mesmos casos: o PDR usa 6–8 frames; o `itp_mc` usa sempre **1 par** no caso
    seguro (5, 7 e 9 iterações do majorante para N = 2, 3, 4) e **15 pares** (35 iterações do
    majorante) no caso inseguro.

    Noutra máquina, mais lenta, os tempos para N = 4 foram cerca de 3× maiores (PDR 447 s /
    711 s, interpolantes 42 s / 637 s), mas a ordem relativa dos algoritmos é a mesma.

    * As funções que fazem **uma só chamada (ou poucas) ao SAT** (`k_inducao`, `e_invariante`,
      `bmc`) crescem devagar, quase linearmente com o tamanho da fórmula: continuam abaixo de
      0,2 s com N = 6. O que é caro é **descobrir** o invariante, não verificá-lo.
    * O **Spacer** é de longe o mais rápido (menos de 1 s até N = 6) e dá o invariante mais
      pequeno.
    * O **PDR** do `pdr_lia` é didático e cresce muito depressa com N. Os lemas vêm com
      disjunções grandes porque a transição é um único `Or` de todas as regras num só ramo
      `do → do`, e o MBP mantém esse `Or`. O número de lemas também cresce muito (14 para N = 2,
      84 para N = 3).
    * Os **interpolantes** são rápidos no caso seguro: o primeiro par (0, 0) já dá um
      interpolante que o majorante torna indutivo. No caso inseguro são lentos: antes de chegar à
      diagonal n + m = 5, onde está o erro, tentam o majorante em todos os pares das diagonais
      anteriores (15 pares).
    * Os três algoritmos dão sempre a mesma resposta, e todos os invariantes passam no
      `e_invariante`.
    * O PDR cresce **10 a 20× por cada processo a mais** (0,8 s → 9 s → 159 s), o que é coerente
      com o espaço de estados: $2^{3N}$ valorações, ou seja ×8 por processo, e lemas cada vez
      maiores.
    * **Limite**: N = 3 é o último valor em que tudo responde em menos de 2 minutos. Com N = 4 o
      PDR e os interpolantes com regeneração demoram entre 3 e 12 minutos, conforme a máquina, por
      isso a tabela corre por omissão com N = 2 e 3. Com N = 5 deixam de ser práticos, como o
      enunciado prevê.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 6. Extra: invariante à mão e k-indução reforçada

    O argumento informal do enunciado ("só há um testemunho") escrito como fórmula (`inv_mao`):

    $$\Big(\bigvee_i t_i\Big)\land\bigwedge_{i<j}\neg(t_i\land t_j)\;\land\;
    \bigwedge_i (c_i\to t_i)$$

    "Há exatamente um testemunho e quem está na SC tem-no". Implica ¬E: se dois processos
    estivessem na SC teriam os dois o testemunho, e só há um. É indutivo porque nenhuma regra
    (sem regeneração) cria testemunhos: *sair* e *passar* tiram-no a um processo e dão-no ao
    seguinte, e *entrar* só é possível com o testemunho.

    `inv_mao_sobre(S, E)` aplica-o a outra cópia E das variáveis, para o usar como propriedade
    no `k_inducao`.
    """)


@app.cell
def _(C, T):
    def inv_mao(S):
        X = S[0]
        N = len(X)
        c = lambda i: X[f"X{i}"][C]
        t = lambda i: X[f"X{i}"][T]
        um_token = And(Or([t(i) for i in range(N)]),
                       *[Not(And(t(i), t(j))) for i in range(N) for j in range(i + 1, N)])
        return And(um_token, *[Implies(c(i), t(i)) for i in range(N)])

    def inv_mao_sobre(S, E):
        return substitute(inv_mao(S), *[(a, b) for k in S[0] for a, b in zip(S[0][k], E[k])])

    return inv_mao, inv_mao_sobre


@app.cell
def _(anel, e_invariante, inv_mao, inv_mao_sobre, k_inducao):
    _linhas = []
    for _N in (2, 3, 4, 5):
        _S = anel(_N)
        _ref = k_inducao(_S, 1, prop=lambda E, S=_S: And(Not(S[4](E)), inv_mao_sobre(S, E)))
        _linhas.append({"N": _N, "inv_mao é invariante (e_invariante)": e_invariante(_S, inv_mao(_S)),
                        "k-indução de ¬E (k=1)": k_inducao(_S, 1)["passo"],
                        "k-indução de ¬E ∧ inv_mao (k=1)": f"base {_ref['base']}, passo {_ref['passo']}"})

    mo.vstack([
        mo.ui.table(_linhas, selection=None),
        mo.md("Com a propriedade reforçada, a k-indução passa logo com **k = 1**."),
    ])


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 7. Testes

    Referência independente: uma **pesquisa em largura** em Python puro, escrita a partir das
    regras do enunciado (não usa o z3 nem o `trans`). Para N = 2 e 3, com e sem regeneração,
    verifica-se que:

    * `init`, `erro` e `trans` coincidem com a referência;
    * `frente` e `tras` encontram o erro à distância mínima;
    * o contra-exemplo do `k_inducao` começa num estado inalcançável;
    * o PDR, o `itp_mc` e o `bmc` dão a resposta da referência, e todos os invariantes passam
      numa verificação independente;
    * o traço do `bmc` é um traço do SFOTS com o comprimento mínimo.
    """)


@app.cell
def _():
    botao_testes = mo.ui.run_button(label="Correr testes")
    botao_testes
    return (botao_testes,)


@app.cell
def _(
    anel,
    bmc,
    botao_testes,
    e_invariante,
    e_traco,
    estado,
    frente,
    interpolate,
    inv_para_bool,
    itp_mc,
    k_inducao,
    renomeia,
    sem_quantificadores,
    sfots_para_cfa,
    tras,
    vars_de,
):
    def _correr_testes():
        """Todos os testes. Tudo é local a esta função."""
        import io, time
        import contextlib as ctx
        from collections import deque
        from z3 import Exists

        resultados = []

        def teste(nome, caso=""):
            """Corre o teste já, apanha exceções e regista ✅/❌."""
            def deco(f):
                t0 = time.time()
                try:
                    with ctx.redirect_stdout(io.StringIO()):
                        r = f()
                    ok, det = r if isinstance(r, tuple) else (r, "")
                except Exception as e:
                    ok, det = False, f"{type(e).__name__}: {e}"
                resultados.append({"ok": "✅" if ok else "❌", "teste": nome, "caso": caso,
                                   "detalhe": det, "tempo (s)": round(time.time() - t0, 1)})
                return f
            return deco

        # ---------- referência: BFS a partir das regras do enunciado ----------
        def muda(e, alt):
            novo = [list(p) for p in e]
            for (j, k), v in alt.items():
                novo[j][k] = v
            return tuple(tuple(p) for p in novo)

        def suc_ref(e, N, reg):
            res = set()
            for i in range(N):
                s = (i + 1) % N
                w, c, t = e[i]
                if not w and not c:          res.add(muda(e, {(i, 0): True}))                               # pedir
                if w and t:                  res.add(muda(e, {(i, 0): False, (i, 1): True}))                # entrar
                if c:                        res.add(muda(e, {(i, 1): False, (i, 2): False, (s, 2): True})) # sair
                if not w and not c and t:    res.add(muda(e, {(i, 2): False, (s, 2): True}))                # passar
                if reg and w and not t:      res.add(muda(e, {(i, 2): True}))                               # regenerar
            return res

        def erro_ref(e):
            return sum(1 for (_w, c, _t) in e if c) >= 2

        def bfs(N, reg):
            ini = tuple((False, False, i == 0) for i in range(N))
            dist, fila = {ini: 0}, deque([ini])
            while fila:
                e = fila.popleft()
                for f in suc_ref(e, N, reg):
                    if f not in dist:
                        dist[f] = dist[e] + 1
                        fila.append(f)
            erros = [d for e, d in dist.items() if erro_ref(e)]
            return dist, (min(erros) if erros else None)

        CASOS = [(N, r) for N in (2, 3) for r in (False, True)]
        REF = {c: bfs(*c) for c in CASOS}

        # ---------- utilitários ----------
        def satisfaz(*fs):
            s = Solver(); s.add(*fs); return s.check() == sat

        def fixa_t(v, E):
            return And([E[f"X{i}"][k] == BoolVal(v[i][k]) for i in range(len(v)) for k in range(3)])

        def le(m, E, N):
            return tuple(tuple(is_true(m.eval(E[f"X{i}"][k], model_completion=True)) for k in range(3))
                         for i in range(N))

        def flat(E):
            return [v for k in E for v in E[k]]

        def inv_ok(S, inv):
            """Verificação independente do invariante (não usa o e_invariante do notebook)."""
            X, X1, init, trans, erro = S
            inv1 = substitute(inv, *zip(flat(X), flat(X1)))
            return (not satisfaz(init(X), Not(inv)) and not satisfaz(inv, trans(X, X1), Not(inv1))
                    and not satisfaz(inv, erro(X)))

        # ================= R1: anel =================
        for N, r in CASOS:
            caso = f"N={N}, regenera={r}"
            dist, d = REF[(N, r)]

            @teste("anel: init = único estado inicial", caso)
            def _f():
                X, X1, init, trans, erro = anel(N, r)
                s = Solver(); s.add(init(X)); s.check()
                e = le(s.model(), X, N); s.add(Not(fixa_t(e, X)))
                return e == tuple((False, False, i == 0) for i in range(N)) and s.check() != sat

            @teste("anel: erro = referência", caso)
            def _f():
                X, X1, init, trans, erro = anel(N, r)
                maus = sum(satisfaz(fixa_t(e, X), erro(X)) != erro_ref(e) for e in dist)
                return maus == 0, f"{maus} estados diferentes"

            @teste("anel: trans = referência", caso)
            def _f():
                X, X1, init, trans, erro = anel(N, r)
                maus = 0
                for e in dist:
                    s = Solver(); s.add(fixa_t(e, X), trans(X, X1)); suc = set()
                    while s.check() == sat:
                        f = le(s.model(), X1, N); suc.add(f); s.add(Not(fixa_t(f, X1)))
                    maus += suc != suc_ref(e, N, r)
                return maus == 0, f"{len(dist)} estados, {maus} diferentes"

        # ================= frente / tras =================
        K = 7
        for N, r in CASOS:
            caso = f"N={N}, regenera={r}"
            d = REF[(N, r)][1]
            esp = d if d is not None and d < K else None

            @teste("frente: 1º n com R_n ∧ E(X_n) SAT", caso)
            def _f():
                S = anel(N, r)
                v = [satisfaz(R, S[4](Xs[-1])) for R, Xs in (frente(S, n) for n in range(K))]
                p = next((n for n, x in enumerate(v) if x), None)
                return p == esp, f"obtido {p}, esperado {esp}"

            @teste("tras: 1º m com U_m ∧ I(Y_m) SAT", caso)
            def _f():
                S = anel(N, r)
                v = [satisfaz(U, S[2](Ys[-1])) for U, Ys in (tras(S, m) for m in range(K))]
                p = next((m for m, x in enumerate(v) if x), None)
                return p == esp, f"obtido {p}, esperado {esp}"

        # ================= R2: k_inducao =================
        for N in (2, 3):
            dist = REF[(N, False)][0]

            @teste("k_inducao: contra-exemplo inalcançável", f"N={N}, k=2")
            def _f():
                res = k_inducao(anel(N), 2)
                tr = res["traco"]
                return (res["base"] == "ok" and res["passo"] == "falha" and len(tr) == 3
                        and erro_ref(tr[-1]) and tr[0] not in dist)

        @teste("k_inducao: caso base apanha o erro", "N=2, regenera, k=7")
        def _f():
            return k_inducao(anel(2, True), 7)["base"] == "falha"

        # ================= R3: PDR =================
        for N, r in CASOS:
            d = REF[(N, r)][1]

            @teste("PDR via sfots_para_cfa", f"N={N}, regenera={r}")
            def _f():
                S = anel(N, r)
                cfa = sfots_para_cfa(S)
                res, w = PDR(cfa, max_N=20, max_passos=5000).resolve()
                esp = "unsat" if d is not None else "sat"
                if res != esp:
                    return False, f"obtido {res}, esperado {esp}"
                if res == "sat":
                    return inv_ok(S, inv_para_bool(S, cfa, w["do"])), "sat; invariante verificado"
                return True, f"unsat; {len(w) - 3} transições"

        # ================= R3: interpolantes =================
        @teste("interpolate: A=a∧p, B=¬a∧q dá a")
        def _f():
            a, p, q = Bool("a_t"), Bool("p_t"), Bool("q_t")
            I = interpolate(And(a, p), And(Not(a), q), [a])
            return I is not None and not satisfaz(Not(I == a)), str(I)

        @teste("interpolate: None se A∧B SAT")
        def _f():
            a = Bool("a_t")
            return interpolate(a, a, [a]) is None

        @teste("sem_quantificadores: ∃b. a∧b = a")
        def _f():
            a, b = Bool("a_t"), Bool("b_t")
            f = sem_quantificadores(Exists([b], And(a, b)))
            return not satisfaz(Not(f == a)), str(f)

        @teste("vars_de + renomeia")
        def _f():
            X, Y = estado(2, "_t"), estado(2, "_u")
            return len(vars_de(X)) == 6 and renomeia(X["X1"][2], X, Y).eq(Y["X1"][2])

        for N, r in CASOS:
            d = REF[(N, r)][1]

            @teste("itp_mc", f"N={N}, regenera={r}")
            def _f():
                S = anel(N, r)
                res, w, st = itp_mc(S, k_max=8, maj_max=20)
                esp = "unsafe" if d is not None else "safe"
                if res != esp:
                    return False, f"obtido {res}, esperado {esp}, {st}"
                if res == "safe":
                    return inv_ok(S, w), f"safe; invariante verificado; {st}"
                return sum(w) == d, f"unsafe; (n,m)={w}; {st}"

        # ================= R4: bmc =================
        for N, r in CASOS:
            dist, d = REF[(N, r)]

            @teste("bmc: traço mais curto e válido", f"N={N}, regenera={r}")
            def _f():
                S = anel(N, r)
                res = bmc(S, 8)
                if d is None:
                    return res is None, "sem traço (correto)"
                traco, regras = res
                valido = (dist.get(traco[0]) == 0
                          and all(b in suc_ref(a, N, r) for a, b in zip(traco, traco[1:]))
                          and erro_ref(traco[-1]))
                return (valido and len(regras) == d and e_traco(S, traco)
                        and all(x[0] != "?" for x in regras)), f"{len(regras)} transições"

        # ================= e_invariante =================
        @teste("e_invariante: rejeita ¬E e True, aceita inv. à mão", "N=2")
        def _f():
            S = anel(2); X = S[0]
            c = lambda i: X[f"X{i}"][1]; t = lambda i: X[f"X{i}"][2]
            mao = And(Or(t(0), t(1)), Not(And(t(0), t(1))), *[Implies(c(i), t(i)) for i in (0, 1)])
            return (not e_invariante(S, Not(S[4](X))) and not e_invariante(S, BoolVal(True))
                    and e_invariante(S, mao))

        return resultados

    mo.stop(not botao_testes.value, mo.md("_Carrega no botão para correr os testes (2–3 minutos)._"))
    _res = _correr_testes()
    _ok = sum(r["ok"] == "✅" for r in _res)
    mo.vstack([
        mo.md(f"## Testes: **{_ok}/{len(_res)}** passaram"),
        mo.ui.table(_res, selection=None, page_size=50),
    ])


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 8. Conclusões

    | alínea | pedido | o que se obteve |
    |---|---|---|
    | 1 | SFOTS em Z3, parametrizado por N | `anel(N, regenerate)`; `init`, `trans` e `erro` são funções sobre estados. Os testes da §7 confirmam que coincidem com uma BFS escrita a partir das regras do enunciado |
    | 2 | mostrar que a k-indução falha | o caso base passa, mas o passo indutivo falha para k = 1, …, 5 (e qualquer k). O contra-exemplo começa num estado com **dois testemunhos** ou com um processo na SC **sem testemunho**, que não é acessível porque nenhuma regra cria testemunhos e só entra na SC quem o tem |
    | 3 | provar a segurança com PDR e interpolantes | os dois respondem **seguro**; os invariantes devolvidos passam no `e_invariante`. São mais fracos que o invariante à mão, mas suficientes |
    | 4 | variante com regeneração | os dois detetam a insegurança (PDR `unsat`, `itp_mc` `unsafe` em (5, 0)); o BMC dá um traço de 5 transições, validado por `e_traco` e pela BFS |
    | 5 | comparar para N crescente | o Spacer é várias ordens de grandeza mais rápido; o PDR do `pdr_lia` cresce 10 a 20× por cada processo a mais (159 s para N = 4); os interpolantes são rápidos no caso seguro e lentos no inseguro. Os três concordam sempre |
    | bónus | invariante à mão e k-indução reforçada | `inv_mao` é indutivo para N = 2, …, 5, e com ele a k-indução passa logo com k = 1 |

    **Ideia principal.** A segurança do anel depende de um facto global ("há exatamente um
    testemunho") que não aparece em nenhuma regra nem na propriedade $\neg\mathsf{E}$. A
    k-indução sozinha não o consegue descobrir; o PDR, os interpolantes e o Spacer descobrem um
    invariante suficiente, cada um à sua maneira e com custos muito diferentes. Quando a regra
    *regenerar* quebra esse facto, todos detetam o erro, e o traço mostra exatamente como.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Uso de LLMs

    Durante o trabalho usaram-se duas conversas com um LLM (Claude). Os links ficam aqui para
    quem quiser ver exatamente o que foi pedido e o que foi respondido.

    ### 1. Pseudocódigo usado como guia

    [https://claude.ai/share/cc688094-5202-452c-9ad3-dd8559d92aae](https://claude.ai/share/cc688094-5202-452c-9ad3-dd8559d92aae)

    **Para que serviu:** antes de escrever código, pediu-se um **pseudocódigo** dos algoritmos
    do enunciado, para ter uma ideia clara dos passos de cada um e de como se ligam entre si.
    Esse pseudocódigo foi usado como **guia** para organizar o notebook (que funções criar, por
    que ordem, e o que cada uma devolve).

    **O que não fez:** o pseudocódigo não é o código final. A implementação em Z3, a ligação ao
    `pdr_lia.py` e os testes da §7 foram escritos e verificados a partir dele, e os resultados
    foram confirmados com o `e_invariante`, o `e_traco` e a pesquisa em largura.

    ### 2. Melhoria dos textos (markdown)

    [https://claude.ai/share/ec043061-afeb-4ebe-9812-5dffd386effa](https://claude.ai/share/ec043061-afeb-4ebe-9812-5dffd386effa)

    **Para que serviu:** depois de o código estar feito, pediu-se ajuda para **melhorar as
    células de texto** do notebook: explicações mais claras de cada secção, a tabela de
    correspondência com o enunciado, as conclusões de cada alínea e a forma de apresentar os
    resultados (tabelas e traços).

    **O que não fez:** não mudou o que os algoritmos fazem nem os resultados; serviu para tornar
    mais legível a explicação do que já estava implementado.
    """)


if __name__ == "__main__":
    app.run()