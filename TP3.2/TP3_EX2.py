import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # TP3 — Exercício 2: raiz quadrada inteira

    Considere o seguinte programa

    ```python
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    As variáveis são inteiros sem sinal de $w$ bits (com $w$ par). Considera-se estado de erro o *overflow* na soma $s+t$.

    Pretende-se:

    1. Identificar o CFA que representa o programa: os locais, as guardas, o transformador de predicados *weakest pre-condition* de cada local e os locais `error` e `stop`.
    2. Escrever os dois sistemas de CHCs, o orientado às pré-condições e o orientado às pós-condições. Tentar resolvê-los com o Spacer em `BitVec`, para $w$ pequeno, e em `Int`; documentar os limites encontrados.
    3. Determinar o maior $\mathsf{B}$, em função de $w$, para o qual o local `error` é inacessível. Provar que o programa é seguro para esse $\mathsf{B}$ e inseguro para $\mathsf{B}+1$.
    4. Provar que o programa termina sempre, usando uma função de *ranking* codificada em CHCs ou a metodologia dos *look-aheads*.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Preparação

    Imports, configuração do z3, código das aulas práticas para trabalhar com CHCs no Spacer e constantes usadas em todas as alíneas.
    """)
    return


@app.cell
def _():
    import time
    import z3
    from pysmt.shortcuts import (
        Symbol, And, Or, Not, Equals, Ite, Int, BV, FALSE,
        GE, GT, LE, LT, Times,
        BVULT, BVULE, BVUGT, BVAdd, BVMul, BVZExt, BVExtract, BVToNatural,
        Solver, simplify,
    )
    from pysmt.typing import INT, BVType

    # O modo de provas do z3 tem de ser ligado antes de se criar qualquer expressão.
    # Fica nesta célula porque todas as outras dependem dela e, por isso, correm depois.
    z3.set_param(proof=True)
    z3.set_param(model=True)
    # Sem modo HTML: o pySMT espera que o z3 responda "sat", "unsat" ou "unknown" em texto simples.
    z3.set_html_mode(False)
    return (
        And,
        BV,
        BVAdd,
        BVExtract,
        BVMul,
        BVToNatural,
        BVType,
        BVUGT,
        BVULE,
        BVULT,
        BVZExt,
        Equals,
        FALSE,
        GE,
        GT,
        INT,
        Int,
        Ite,
        LE,
        LT,
        Not,
        Or,
        Solver,
        Symbol,
        Times,
        simplify,
        time,
        z3,
    )


@app.cell
def _(z3):
    # Código das aulas práticas: utilitários para CHCs e Spacer (Ts, solve_horn, ...).
    # Alteração: solve_horn aceita um tempo limite (timeout, em milissegundos).

    class HtmlStr(object):
        def __init__(self, s):
            self._s = str(s)
            self._s = self._s.replace('\n', '<br/>')

        def _repr_html_(self):
            return self._s

        def __repr__(self):
            return repr(self._s)
        def __str__(self):
            return str(self._s)

    def chc_to_str(chc):
        if z3.in_html_mode():
            return chc_to_html(chc)
        else:
            return chc_to_txt(chc)

    def chc_to_html(chc):
        import io
        out = io.StringIO()

        for cls in chc:
            print(cls, '<br/>', file=out)

        return HtmlStr(out.getvalue())

    def chc_to_txt(chc):
        import io
        out = io.StringIO()
        for cls in chc:
            print(cls, file=out)
        return out.getvalue()

    class SpacerProof(object):
        def __init__(self, pf_ast):
            # strip off last mp to false
            self._ast = pf_ast.children()[0]

        def _get_fact(self, ast):
            return ast.children()[-1]

        def _to_dot_rec(self, ast, graph, visited):
            if ast.get_id() in visited:
                return

            visited.add(ast.get_id())

            dst = str(self._get_fact(ast).get_id())
            kids = ast.children()
            for k in kids[1:-1]:
                k_fact = self._get_fact(k)
                if k_fact.get_id() not in visited:
                    graph.node(str(k_fact.get_id()), str(k_fact))
                    visited.add(k_fact.get_id())
                    self._to_dot_rec(k, graph, visited)
                graph.edge(str(k_fact.get_id()), dst)

        def to_dot(self):
            import graphviz
            g = graphviz.Digraph()

            visited = set()

            fact = self._get_fact(self._ast)
            id = fact.get_id()
            g.node(str(id), str(fact))
            visited.add(id)
            self._to_dot_rec(self._ast, g, visited)
            return g

        def _repr_mimebundle_(self, include, exclude, **kwargs):
            return self.to_dot()._repr_mimebundle_(include, exclude, **kwargs)

        def __str__(self):
            return str(self.to_dot())
        def raw(self):
            return self._ast


    # (a configuração do z3 - provas, modelos e modo HTML - está na célula de imports)

    # wrapper to solve CHC constraints and extract result
    def solve_horn(chc, pp=False, q3=False, max_unfold=10, verbosity=0, timeout=None):
        z3.set_param(verbose=verbosity)

        s = z3.SolverFor('HORN')
        s.set('engine', 'spacer')
        if timeout is not None:
            # tempo limite em milissegundos; se esgotar, check() devolve unknown
            s.set('timeout', timeout)
        s.set('spacer.order_children', 2)
        if not pp:
            s.set('xform.inline_eager', False)
            s.set('xform.inline_linear', False)
            s.set('xform.slice', False)

        if max_unfold > 0:
            s.set('spacer.max_level', max_unfold)

        if q3:
            # allow quantified variables in pobs
            s.set('spacer.ground_pobs', False)
            # enable quantified generalization
            s.set('spacer.q3.use_qgen', True)

        # add constraints to solver
        s.add(chc)
        if verbosity > 0:
            print(s.sexpr())
        # run solver
        res = s.check()
        # extract model or proof
        answer = None
        if res == z3.sat:
            answer = s.model()
        elif res == z3.unsat:
            answer = s.proof()
        return res, answer

    class Ts(object):
        """A transition system

        Example usage
        >>> T = Ts('Ts0')
        >>> x, x_out = T.add_var(z3.IntSort(), name='x')
        >>> T.Init = x <= 0
        >>> T.Tr = z3.And(x < 5, x_out == x + 1)
        >>> T.Bad = x >= 10
        >>> T                                   #doctest: +NORMALIZE_WHITESPACE
        Transition System: Ts0
            Init: v_0 <= 0
            Bad: v_0 >= 10
            Tr: And(v_0 < 5, v_out_0 == v_0 + 1)
        """
        def __init__(self, name='Ts'):
            # string name
            self.name = name
            # state variables (pair of input and output)
            self._vars = []
            # inputs
            self._inputs = []
            # a map from optional names to state variables
            self._named_vars = dict()

            # maps state variable index to optional name
            self._var_names = list()

            # Transition relation
            self.Tr = z3.BoolVal(True)
            # Initial condition
            self.Init = z3.BoolVal(True)
            # Bad states
            self.Bad = z3.BoolVal(False)


        def add_var(self, sort, name=None):
            '''Add a state variable of a given sort. Returns a pair (pre, post)
               of a pre- and post- state versions of the variable
            '''
            pre, post = self._new_var_name(name=name)
            v_in = z3.Const(pre, sort)
            v_out = z3.Const(post, sort)
            self._vars.append((v_in, v_out))
            self._var_names.append(name)
            if name is not None:
                self._named_vars[name] = (v_in, v_out) 

            return (v_in, v_out)

        def get_var(self, idx):
            """Returns a pair of pre- and post-variables with a given index or name

            If idx is not an int it is interpreted as a name.
            Otherwise, it is interpreted as a variable index.

            >>> T = Ts('Ts0')
            >>> x, x_out = T.add_var(z3.IntSort(), name='x')
            >>> y, y_out = T.add_var(z3.IntSort(), name='y')
            >>> x
            v_0

            >>> T.get_var(1)
            (v_1, v_out_1)

            >>> T.get_var('x')
            (v_0, v_out_0)

            """
            if isinstance(idx, int):
                return self._vars[idx]
            elif idx in self._named_vars:
                return self._named_vars[idx]
            return None

        def get_var_name(self, idx):
            if idx < len(self._var_names):
                return self._var_names[idx]
            return None

        def get_pre_var(self, idx):
            """Returns a pre-state variable with a given name/index"""
            res = self.get_var(idx)
            if res is not None:
                return res[0]
            return None

        def get_pre_vars(self, vars):
            """Returns a tuple of pre-state variables with given names"""
            return (self.get_pre_var(v) for v in vars.split())

        def get_post_var(self, idx):
            """Returns a post-state variable with a given name"""
            res = self.get_var(idx)
            if res is not None:
                return res[1]
            return None

        def add_input(self, sort, name=None):
            '''Add an input of a given sort'''
            v = z3.Const(self._new_input_name(name=name), sort)
            self._inputs.append(v)
            return v

        def inputs(self):
            return self._inputs
        def pre_vars(self):
            return [u for (u, v) in self._vars]
        def post_vars(self):
            return [v for (u, v) in self._vars]
        def vars(self):
            return self.pre_vars() + self.post_vars()
        def pre_post_vars(self):
            return self._vars
        def all(self):
            return self.vars() + self.inputs()
        def sig(self):
            return [v.sort() for (u, v) in self._vars]
        def to_post(self, e):
            '''Rename expression over pre-state variables to post-state variables

            >>> T = Ts('Ts0')
            >>> x, x_out = T.add_var(z3.IntSort(), 'x')
            >>> y, y_out = T.add_var(z3.IntSort(), 'y')
            >>> e = x > y
            >>> T.to_post(x > y)
            v_out_0 > v_out_1
            '''
            return z3.substitute(e, *self._vars)

        def _new_input_name(self, name=None):
            if name is not None:
                return str(name)
            else:
                return self._mk_input_name(len(self._inputs))

        def _mk_input_name(self, idx):
            return 'i_' + str(idx)

        def _new_var_name(self, name=None):
            if name is not None:
                assert name not in self._named_vars
                assert str(name) not in self._named_vars
                return str(name), str(name) + "'" 
            else:
                idx = len(self._vars)
                return self._mk_var_name(idx), self._mk_post_var_name(idx)

        def _mk_var_name(self, idx):
            return 'v_' + str(idx)
        def _mk_post_var_name(self, idx):
            return 'v_out_' + str(idx)

        def __repr__(self):
            return 'Transition System: ' + self.name + '\n' + \
                '\tInit: ' + str(self.Init) + '\n' + \
                '\tBad: ' + str(self.Bad) + '\n' + \
                '\tTr: ' + str(self.Tr)

        def __str__(self):
            return repr(self)

    return Ts, chc_to_str, solve_horn


@app.cell
def _(BVAdd, BVULT, Int):
    W = 8                                                                   # nº de bits nas provas com pySMT
    LOOP, BODY, SUM, STOP, ERROR = Int(0), Int(1), Int(2), Int(3), Int(4)   # locais do CFA (valores de pc)

    def Bmax(w):
        return (2**(w//2) - 1)**2

    def overflow(a, b):
        # overflow numa soma sem sinal: o resultado "dá a volta" e fica menor do que a parcela
        return BVULT(BVAdd(a, b), a)

    return BODY, Bmax, ERROR, LOOP, STOP, SUM, W, overflow


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea 1 — CFA do programa

    O CFA tem cinco locais, identificados pelo valor de `pc`:

    | Local | `pc` | O que acontece |
    |:--|:--|:--|
    | `loop` | 0 | teste da guarda do `while` |
    | `body` | 1 | `r, t = r + 1, t + 2` |
    | `sum` | 2 | `s = s + t`, onde pode ocorrer *overflow* |
    | `stop` | 3 | fim do programa (`OUTPUT r` e `assert`) |
    | `error` | 4 | *overflow* na soma $s + t$ |

    **Estado inicial** (entrada em `loop`): $0 \le n < B$, $r = 0$, $s = 1$, $t = 1$.

    **Arestas e guardas** (as variáveis que não aparecem mantêm o valor):

    - `loop` → `body`: guarda $s \le n$
    - `loop` → `stop`: guarda $s > n$
    - `body` → `sum`: sem guarda; $r := r + 1$, $t := t + 2$
    - `sum` → `error`: guarda $\mathit{overflow}(s, t)$, que em $w$ bits sem sinal é $s + t < s$
    - `sum` → `loop`: guarda $\neg\,\mathit{overflow}(s, t)$; $s := s + t$

    **Transformadores *weakest pre-condition*.** Para cada local $\ell$, $\mathit{wp}_\ell$ é a condição que, verificada em $\ell$, garante que o resto da execução corre bem:

    $$
    \begin{aligned}
    \mathit{wp}_{\mathtt{stop}} &= r^2 \le n < (r+1)^2 \\
    \mathit{wp}_{\mathtt{error}} &= \bot \\
    \mathit{wp}_{\mathtt{sum}} &= \neg\,\mathit{overflow}(s,t) \wedge \mathit{wp}_{\mathtt{loop}}[s := s+t] \\
    \mathit{wp}_{\mathtt{body}} &= \mathit{wp}_{\mathtt{sum}}[r := r+1,\ t := t+2] \\
    \mathit{wp}_{\mathtt{loop}} &= (s \le n \rightarrow \mathit{wp}_{\mathtt{body}}) \wedge (s > n \rightarrow \mathit{wp}_{\mathtt{stop}})
    \end{aligned}
    $$

    O programa está correto quando $0 \le n < B \rightarrow \mathit{wp}_{\mathtt{loop}}[r, s, t := 0, 1, 1]$. Para a segurança (só o local `error`), usa-se $\mathit{wp}_{\mathtt{stop}} = \top$. Como `loop` está num ciclo, estas equações definem $\mathit{wp}_{\mathtt{loop}}$ como um ponto fixo; na prática, aproxima-se desenrolando o ciclo $k$ vezes.

    ### O CFA como sistema de transições

    Codificação em pySMT, usada nas alíneas 3 e 4. Os locais `stop` e `error` têm uma transição para si próprios, para que qualquer execução possa continuar (necessário no BMC e no k-induction). O estado inicial depende de $B$, por isso `mk_init(B)` devolve o predicado `init` para esse valor.
    """)
    return


@app.cell
def _(
    And,
    BODY,
    BV,
    BVAdd,
    BVType,
    BVUGT,
    BVULE,
    BVULT,
    ERROR,
    Equals,
    INT,
    LOOP,
    Not,
    Or,
    STOP,
    SUM,
    Symbol,
    W,
    overflow,
):
    def declare(i):
        state = {}
        state['pc'] = Symbol('pc'+str(i), INT)
        state['n'] = Symbol('n'+str(i), BVType(W))
        state['r'] = Symbol('r'+str(i), BVType(W))
        state['s'] = Symbol('s'+str(i), BVType(W))
        state['t'] = Symbol('t'+str(i), BVType(W))
        return state

    def mk_init(B):
        def init(state):
            return And(Equals(state['pc'], LOOP), BVULT(state['n'], BV(B, W)),
                       Equals(state['r'], BV(0, W)), Equals(state['s'], BV(1, W)), Equals(state['t'], BV(1, W)))
        return init

    def trans(curr, prox):
        n, r, s, t = curr['n'], curr['r'], curr['s'], curr['t']
        igual = lambda vs: And([Equals(prox[v], curr[v]) for v in vs])    # variáveis que não mudam
        t01 = And(Equals(curr['pc'], LOOP), BVULE(s, n), Equals(prox['pc'], BODY), igual('nrst'))
        t03 = And(Equals(curr['pc'], LOOP), BVUGT(s, n), Equals(prox['pc'], STOP), igual('nrst'))
        t12 = And(Equals(curr['pc'], BODY), Equals(prox['pc'], SUM),
                  Equals(prox['r'], BVAdd(r, BV(1, W))), Equals(prox['t'], BVAdd(t, BV(2, W))), igual('ns'))
        t24 = And(Equals(curr['pc'], SUM), overflow(s, t), Equals(prox['pc'], ERROR), igual('nrst'))
        t20 = And(Equals(curr['pc'], SUM), Not(overflow(s, t)), Equals(prox['pc'], LOOP),
                  Equals(prox['s'], BVAdd(s, t)), igual('nrt'))
        t33 = And(Equals(curr['pc'], STOP), Equals(prox['pc'], STOP), igual('nrst'))
        t44 = And(Equals(curr['pc'], ERROR), Equals(prox['pc'], ERROR), igual('nrst'))
        return Or(t01, t03, t12, t24, t20, t33, t44)

    def no_error(state):
        return Not(Equals(state['pc'], ERROR))

    return declare, mk_init, no_error, trans


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### O wp calculado desenrolando o ciclo

    As funções seguintes juntam `body` e `sum` num único passo do ciclo e desenrolam-no $k$ vezes:

    - `ex1_safety(val, k)` calcula a condição dual do wp de segurança: os estados em `loop` a partir dos quais se chega a `error` em até $k$ voltas. Se o estado inicial com $n$ = `val` a satisfaz, o programa é inseguro para esse $n$.
    - `stops(val, k)` calcula os estados a partir dos quais se chega a `stop` em até $k$ voltas, sem *overflow*.
    """)
    return


@app.cell
def _(
    And,
    BV,
    BVAdd,
    BVType,
    BVULE,
    Not,
    Or,
    Solver,
    Symbol,
    W,
    overflow,
    simplify,
):
    def ex1_safety(val, k):
        n, r, s, t = [Symbol(v, BVType(W)) for v in ['n', 'r', 's', 't']]
        um, dois = BV(1, W), BV(2, W)

        erro = And(BVULE(s, n), overflow(s, BVAdd(t, dois)))
        wp = erro
        for i in range(k):
            wp_assign = And(
                BVULE(s, n),
                Not(overflow(s, BVAdd(t, dois))),
                wp.substitute({r: BVAdd(r, um), s: BVAdd(s, BVAdd(t, dois)), t: BVAdd(t, dois)})
            )
            wp = Or(erro, wp_assign)
            wp = simplify(wp)

            with Solver(name="z3") as solver:
                solver.add_assertion(wp.substitute({n: BV(val, W), r: BV(0, W), s: BV(1, W), t: BV(1, W)}))
                if solver.solve():
                    print(f"Unsafe para n = {val}")
                    return False
        print(f"Safe para n = {val}")
        return True

    return (ex1_safety,)


@app.cell
def _(ex1_safety):
    ex1_safety(128, 20)
    return


@app.cell
def _(ex1_safety):
    ex1_safety(255, 20)
    return


@app.cell
def _(
    And,
    BV,
    BVAdd,
    BVType,
    BVUGT,
    BVULE,
    Not,
    Or,
    Solver,
    Symbol,
    W,
    overflow,
    simplify,
):
    def stops(val, k):
        n, r, s, t = [Symbol(v, BVType(W)) for v in ['n', 'r', 's', 't']]
        um, dois = BV(1, W), BV(2, W)

        stop = BVUGT(s, n)
        wp = stop
        for i in range(k):
            wp = Or(stop, And(BVULE(s, n), Not(overflow(s, BVAdd(t, dois))),
                              wp.substitute({r: BVAdd(r, um), s: BVAdd(s, BVAdd(t, dois)), t: BVAdd(t, dois)})))
            wp = simplify(wp)

        with Solver(name="z3") as solver:
            solver.add_assertion(wp.substitute({n: BV(val, W), r: BV(0, W), s: BV(1, W), t: BV(1, W)}))
            if solver.solve():
                print(f"Programa termina em stop para n = {val}")
                return True
        print(f"Programa não chega a stop em {k} voltas para n = {val}")
        return False

    return (stops,)


@app.cell
def _(stops):
    stops(128, 20)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea 2 — Sistemas de CHCs e Spacer

    O CFA é descrito como um sistema de transições do z3 (`mk_raiz`), com variáveis `pc, n, r, s, t`:

    - em `BitVec` de $w$ bits, as comparações são sem sinal e o *overflow* é $s + t < s$;
    - em `Int` não há *overflow*, por isso é simulado pela condição $s + t \ge 2^w$.

    Em ambos os casos, os estados maus são os de `pc == 4` (`error`).
    """)
    return


@app.cell
def _(Ts, z3):
    def mk_raiz(w, B, bv=True):
        T = Ts('raiz')
        S = z3.BitVecSort(w) if bv else z3.IntSort()
        pc, pc_out = T.add_var(z3.IntSort(), name='pc')
        n, n_out = T.add_var(S, name='n')
        r, r_out = T.add_var(S, name='r')
        s, s_out = T.add_var(S, name='s')
        t, t_out = T.add_var(S, name='t')
        if bv:
            le, lt = z3.ULE, z3.ULT
            ovf = lambda a, b: z3.ULT(a + b, a)
        else:
            le, lt = (lambda a, b: a <= b), (lambda a, b: a < b)
            ovf = lambda a, b: a + b >= 2**w
        T.Init = z3.And(pc == 0, le(0, n), lt(n, B), r == 0, s == 1, t == 1)
        T.Tr = z3.Or(
            z3.And(pc == 0, le(s, n), pc_out == 1, n_out == n, r_out == r, s_out == s, t_out == t),              # loop -> body
            z3.And(pc == 0, lt(n, s), pc_out == 3, n_out == n, r_out == r, s_out == s, t_out == t),              # loop -> stop
            z3.And(pc == 1, pc_out == 2, n_out == n, r_out == r + 1, s_out == s, t_out == t + 2),                # body -> sum
            z3.And(pc == 2, ovf(s, t), pc_out == 4, n_out == n, r_out == r, s_out == s, t_out == t),             # sum -> error
            z3.And(pc == 2, z3.Not(ovf(s, t)), pc_out == 0, n_out == n, r_out == r, s_out == s + t, t_out == t)) # sum -> loop
        T.Bad = (pc == 4)
        return T

    return (mk_raiz,)


@app.cell
def _(Bmax, mk_raiz):
    _ts = mk_raiz(4, Bmax(4), bv=False)
    print(_ts)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Os dois sistemas de CHCs

    **Orientado às pós-condições** (`vc_gen(T)`). O predicado $\mathit{Inv}$ descreve uma sobre-aproximação dos estados alcançáveis a partir do estado inicial:

    $$
    \begin{aligned}
    &\mathit{Init}(x) \rightarrow \mathit{Inv}(x) \\
    &\mathit{Inv}(x) \wedge \mathit{Tr}(x, x') \rightarrow \mathit{Inv}(x') \\
    &\mathit{Inv}(x) \wedge \mathit{Bad}(x) \rightarrow \bot
    \end{aligned}
    $$

    **Orientado às pré-condições** (`vc_gen(dual(T))`). O sistema dual troca `Init` com `Bad` e inverte o sentido das transições. O predicado passa a descrever os estados a partir dos quais se pode chegar a `error`; a sua negação é a pré-condição que garante a segurança:

    $$
    \begin{aligned}
    &\mathit{Bad}(x) \rightarrow \mathit{Inv}(x) \\
    &\mathit{Inv}(x) \wedge \mathit{Tr}(x', x) \rightarrow \mathit{Inv}(x') \\
    &\mathit{Inv}(x) \wedge \mathit{Init}(x) \rightarrow \bot
    \end{aligned}
    $$

    Com `solve_horn` (solver `HORN` do z3, motor Spacer), `sat` significa que existe uma solução para $\mathit{Inv}$, ou seja, o programa é seguro; `unsat` significa que há um contraexemplo, ou seja, o local `error` é alcançável. Estes sistemas tratam só do local `error`; o `assert` final é provado na alínea 3, com o invariante reforçado.
    """)
    return


@app.cell
def _(z3):
    def vc_gen(T):
        Inv = z3.Function('Inv', *(T.sig() + [z3.BoolSort()]))
        InvPre = Inv(*T.pre_vars())
        InvPos = Inv(*T.post_vars())

        all_vars = T.all()
        vc_init = z3.ForAll(all_vars, z3.Implies(T.Init, InvPre))
        vc_ind = z3.ForAll(all_vars, z3.Implies(z3.And(InvPre, T.Tr), InvPos))
        vc_bad = z3.ForAll(all_vars, z3.Implies(z3.And(InvPre, T.Bad), z3.BoolVal(False)))

        return [vc_init, vc_ind, vc_bad], InvPre

    return (vc_gen,)


@app.cell
def _(Ts, z3):
    def dual(T):
        D = Ts(T.name + '_dual')
        troca = []
        for i, (v, v_next) in enumerate(T.pre_post_vars()):
            D.add_var(v.sort(), name=T.get_var_name(i))
            troca += [(v, v_next), (v_next, v)]
        D.Init = T.Bad
        D.Tr = z3.substitute(T.Tr, *troca)
        D.Bad = T.Init
        return D

    return (dual,)


@app.cell
def _(Bmax, chc_to_str, dual, mk_raiz, vc_gen):
    _ts = mk_raiz(4, Bmax(4), bv=False)
    _vc_pos, _ = vc_gen(_ts)
    _vc_pre, _ = vc_gen(dual(_ts))
    print("CHCs orientados às pós-condições (Int, w = 4):")
    print(chc_to_str(_vc_pos))
    print("CHCs orientados às pré-condições (Int, w = 4):")
    print(chc_to_str(_vc_pre))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Resolver com o Spacer

    Primeiro com `Int` e $w = 4$, para ver os invariantes que o Spacer encontra. `max_unfold=0` tira o limite de níveis do Spacer.
    """)
    return


@app.cell
def _(Bmax, dual, mk_raiz, solve_horn, vc_gen):
    _ts = mk_raiz(4, Bmax(4), bv=False)

    _vc, _inv = vc_gen(_ts)
    _res, _ans = solve_horn(_vc, max_unfold=0)
    print("pós:", _res)
    print("Inv =", _ans.eval(_inv))

    _vc_pre, _inv_pre = vc_gen(dual(_ts))
    _res, _ans = solve_horn(_vc_pre, max_unfold=0)
    print("pré:", _res)
    print("Inv =", _ans.eval(_inv_pre))

    _ts1 = mk_raiz(4, Bmax(4) + 1, bv=False)
    _vc, _inv = vc_gen(_ts1)
    _res, _ans = solve_horn(_vc, max_unfold=0)
    print("pós com B + 1:", _res)
    return


@app.cell
def _(Bmax, dual, mk_raiz, solve_horn, vc_gen):
    for _B in [Bmax(4), Bmax(4) + 1]:
        for _nome, _T in [('pós', mk_raiz(4, _B, bv=True)), ('pré', dual(mk_raiz(4, _B, bv=True)))]:
            _vc, _inv = vc_gen(_T)
            _res, _ans = solve_horn(_vc, max_unfold=0)
            print(f"BitVec w=4 B={_B:2} {_nome}: {_res}")

    for _w in [4, 6]:
        for _B in [Bmax(_w), Bmax(_w) + 1]:
            _vc, _inv = vc_gen(mk_raiz(_w, _B, bv=False))
            _res, _ans = solve_horn(_vc)                       # max_unfold=10, o valor por omissão
            print(f"Int w={_w} B={_B:2} pós, max_unfold=10: {_res}")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Experiências: limites do Spacer

    Cada combinação (teoria × $B$ × sistema) corre com um limite de 60 s; quando o limite se esgota, o Spacer responde `unknown`. As experiências só correm quando se carrega no botão. Tempo aproximado por valor de $w$: segundos para $w = 4$, cerca de 1,5 min para $w = 6$, cerca de 4 min para $w = 8$ e cerca de 8 min para $w = 10$.
    """)
    return


@app.cell
def _(mo):
    escolha_w = mo.ui.multiselect(options=["4", "6", "8", "10"], value=["4", "6", "8"], label="Valores de w")
    botao_experiencias = mo.ui.run_button(label="Correr as experiências")
    mo.hstack([escolha_w, botao_experiencias], justify="start")
    return botao_experiencias, escolha_w


@app.cell
def _(
    Bmax,
    botao_experiencias,
    dual,
    escolha_w,
    mk_raiz,
    mo,
    solve_horn,
    time,
    vc_gen,
):
    mo.stop(not botao_experiencias.value, mo.md("*Carrega no botão acima para correr as experiências.*"))

    _linhas = ["| w | teoria | B | sistema | resultado | tempo (s) |", "|:--|:--|:--|:--|:--|:--|"]
    for _w in sorted(int(_x) for _x in escolha_w.value):
        for _bv in [True, False]:
            for _B in [Bmax(_w), Bmax(_w) + 1]:
                for _nome, _f in [('pós', lambda T: T), ('pré', dual)]:
                    _vc, _inv = vc_gen(_f(mk_raiz(_w, _B, _bv)))
                    _t0 = time.time()
                    _res, _ans = solve_horn(_vc, max_unfold=0, timeout=60000)
                    _dt = time.time() - _t0
                    _teoria = 'BitVec' if _bv else 'Int'
                    print(f"w={_w} {_teoria:6} B={_B:3} {_nome}: {str(_res):7} {_dt:6.2f}s")
                    _linhas.append(f"| {_w} | {_teoria} | {_B} | {_nome} | {_res} | {_dt:.2f} |")
    mo.md("\n".join(_linhas))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Limites encontrados

    Resultados observados (limite de 60 s por execução; os tempos dependem da máquina e da versão do z3):

    | w | BitVec, pós | BitVec, pré | Int, pós | Int, pré |
    |:--|:--|:--|:--|:--|
    | 4 | < 1 s | < 1 s | < 1 s | < 1 s |
    | 6 | `unknown` (60 s) com $B$; ≈ 8 s com $B+1$ | ≈ 2 s | ≈ 1–3 s | ≈ 1–2 s |
    | 8 | `unknown` (60 s) | ≈ 26–28 s | ≈ 12–23 s | ≈ 16 s |
    | 10 | `unknown` (60 s) | `unknown` (60 s) | `unknown` (60 s) | `unknown` (60 s) |

    - **Nível máximo do Spacer.** Com o valor por omissão de `solve_horn` (`max_unfold=10`), o Spacer não passa do nível 10 e responde `unknown`, mesmo em `Int` com $w = 4$. É preciso tirar o limite (`max_unfold=0`).
    - **`BitVec`.** Com $w = 4$ os dois sistemas respondem logo. A partir de $w = 6$ o sistema orientado às pós-condições deixa de responder dentro do limite no caso seguro, e com $w = 10$ nenhum dos dois responde. O custo cresce muito depressa com $w$: o solver raciocina bit a bit, e cada bit a mais multiplica o número de estados possíveis.
    - **`Int`.** O *overflow* passa a ser uma restrição linear ($s + t \ge 2^w$), e os dois sistemas respondem até $w = 8$. Mas o invariante natural deste programa é quadrático ($s = (r+1)^2$, $t = 2r + 1$), e os lemas que o Spacer aprende são desigualdades lineares: o `Inv` que encontra (impresso acima) é uma conjunção de muitas desigualdades que só servem para aquele $w$. Por isso o tempo também cresce com $w$, e com $w = 10$ já não há resposta dentro do limite.
    - **Pré vs. pós.** Em `BitVec`, o sistema orientado às pré-condições foi sempre mais rápido; em `Int`, as diferenças são pequenas e vão nos dois sentidos.
    - **Âmbito.** Estes sistemas só tratam do local `error`. O `assert` final (que exigiria quadrados nos CHCs) é provado na alínea 3, com o invariante reforçado.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea 3 — O maior B

    No início de cada volta do ciclo verifica-se $t = 2r + 1$ e $s = (r+1)^2$. Quando o corpo executa ($s \le n$), passa a ter-se $r' = r + 1$, $t' = 2r' + 1$ e $s = r'^2$, e a soma calcula $s + t' = (r'+1)^2$. Há *overflow* exatamente quando $(r'+1)^2 \ge 2^w$, isto é, quando $r' \ge 2^{w/2} - 1$ (é aqui que interessa $w$ ser par: $2^w$ é um quadrado perfeito). Como só se chega a essa soma com $r'^2 = s \le n$, o local `error` é alcançável se e só se algum $n$ admissível satisfaz $n \ge (2^{w/2} - 1)^2$. Assim, o maior $B$ para o qual `error` é inacessível é

    $$
    B_{\max}(w) = (2^{w/2} - 1)^2 ,
    $$

    ou seja, $B = 225$ para $w = 8$ (a função `Bmax`). Com $B + 1$, o valor $n = B$ passa a ser admissível e provoca *overflow*.

    ### Verificação com o wp desenrolado

    Com $n < 225$ o ciclo dá no máximo 14 voltas, por isso desenrolar 20 vezes cobre todas as execuções.
    """)
    return


@app.cell
def _(
    And,
    BV,
    BVAdd,
    BVType,
    BVULE,
    BVULT,
    Not,
    Or,
    Solver,
    Symbol,
    W,
    overflow,
    simplify,
):
    def strong_pre(B, k):
        n, r, s, t = [Symbol(v, BVType(W)) for v in ['n', 'r', 's', 't']]
        um, dois = BV(1, W), BV(2, W)

        erro = And(BVULE(s, n), overflow(s, BVAdd(t, dois)))
        wp = erro
        for i in range(k):
            wp_assign = And(
                BVULE(s, n),
                Not(overflow(s, BVAdd(t, dois))),
                wp.substitute({r: BVAdd(r, um), s: BVAdd(s, BVAdd(t, dois)), t: BVAdd(t, dois)})
            )
            wp = Or(erro, wp_assign)
            wp = simplify(wp)

            with Solver(name="z3") as solver:
                solver.add_assertion(And(BVULT(n, BV(B, W)), wp.substitute({r: BV(0, W), s: BV(1, W), t: BV(1, W)})))
                if solver.solve():
                    print(f"Unsafe com B = {B}: n = {solver.get_model().get_py_value(n)}")
                    return False
        print(f"Safe para B = {B}")
        return True

    return (strong_pre,)


@app.cell
def _(Bmax, W, strong_pre):
    strong_pre(Bmax(W), 20)
    return


@app.cell
def _(Bmax, W, strong_pre):
    strong_pre(Bmax(W) + 1, 20)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### B + 1 é inseguro: contraexemplo com BMC
    """)
    return


@app.cell
def _(Not, Or, Solver):
    def bmc_always(declare, init, trans, prop, K):
        for k in range(1, K+1):
            with Solver(name="z3") as s:
                estados = [declare(i) for i in range(k+1)]
                s.add_assertion(init(estados[0]))

                for i in range(k):
                    s.add_assertion(trans(estados[i], estados[i+1]))

                violation = Or(
                    [Not(prop(estados[i])) for i in range(k + 1)]
                )

                s.add_assertion(violation)

                if s.solve():
                    model = s.get_model()
                    print("Contra-exemplo encontrado")
                    for i , estado in enumerate(estados):
                        print(f"Estado {i}")
                        for nome, var in estado.items():
                            val = model.get_py_value(var)
                            if var.symbol_type().is_real_type():
                                print(f"    {nome} = {float(val)}")
                            else:
                                print(f"    {nome} = {val}")
                        print()
                    return False
        print(f"Propriedade válida até {K}")
        return True

    return (bmc_always,)


@app.cell
def _(Bmax, W, bmc_always, declare, mk_init, no_error, trans):
    bmc_always(declare, mk_init(Bmax(W) + 1), trans, no_error, 50)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### B é seguro: invariante indutivo

    O invariante reforçado descreve, para cada local, a relação entre `r`, `s` e `t`. Os quadrados são calculados em $2w$ bits (extensão com zeros), para não darem a volta. O local `error` fica com o invariante falso, por isso provar o invariante prova que `error` é inacessível; em `stop`, o invariante inclui a pós-condição $r^2 \le n < (r+1)^2$.
    """)
    return


@app.cell
def _(And, Not, Solver):
    def induction_always(declare, init, trans, inv):
        s = declare(0)
        s_next = declare(1)
        with Solver(name="z3") as solver:
            caso_base = And(init(s), Not(inv(s)))
            solver.add_assertion(caso_base)
            if solver.solve():
                print("Unsafe")
                print("CE:" , solver.get_model())
                return False

            solver.reset_assertions()

            passo_indutivo = And(inv(s), trans(s, s_next), Not(inv(s_next)))
            solver.add_assertion(passo_indutivo)
            if solver.solve():
                print("Unsafe passo indutivo")
                print("CE:", solver.get_model())
                return False

            print("Safe")
            return True

    return (induction_always,)


@app.cell
def _(
    And,
    BODY,
    BV,
    BVAdd,
    BVMul,
    BVULE,
    BVULT,
    BVZExt,
    Equals,
    FALSE,
    Ite,
    LOOP,
    STOP,
    SUM,
    W,
):
    def mk_stronger_inv(B):
        def stronger_inv(state):
            pc = state['pc']
            n, r, s, t = [BVZExt(state[v], W) for v in ['n', 'r', 's', 't']]      # 2W bits: os quadrados não dão a volta
            um = BV(1, 2*W)
            quadrado = lambda x: BVMul(x, x)
            return And(
                BVULT(state['n'], BV(B, W)),
                Equals(t, BVAdd(BVMul(BV(2, 2*W), r), um)),                          # t = 2r + 1
                Ite(Equals(pc, LOOP), And(Equals(s, quadrado(BVAdd(r, um))), BVULE(quadrado(r), n)),
                Ite(Equals(pc, BODY), And(Equals(s, quadrado(BVAdd(r, um))), BVULE(s, n)),
                Ite(Equals(pc, SUM),  And(Equals(s, quadrado(r)), BVULE(s, n)),
                Ite(Equals(pc, STOP), And(Equals(s, quadrado(BVAdd(r, um))), BVULE(quadrado(r), n), BVULT(n, s)),
                    FALSE())))))                                                     # error (ou outro pc): impossível
        return stronger_inv

    return (mk_stronger_inv,)


@app.cell
def _(Bmax, W, declare, induction_always, mk_init, mk_stronger_inv, trans):
    induction_always(declare, mk_init(Bmax(W)), trans, mk_stronger_inv(Bmax(W)))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Com $B + 1$ o passo indutivo falha, o que é coerente com o contraexemplo do BMC.
    """)
    return


@app.cell
def _(Bmax, W, declare, induction_always, mk_init, mk_stronger_inv, trans):
    induction_always(declare, mk_init(Bmax(W) + 1), trans, mk_stronger_inv(Bmax(W) + 1))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### k-indução

    A mesma prova com k-indução (versão com o caso base verificado prefixo a prefixo e um solver novo para o passo indutivo).
    """)
    return


@app.cell
def _(Not, Solver):
    def kinduction_always(declare, init, trans, inv, k):
        with Solver(name="z3") as solver:
            states = [declare(i) for i in range(k)]
            solver.add_assertion(init(states[0]))

            for i in range(k):
                solver.push()
                solver.add_assertion(Not(inv(states[i])))
                if solver.solve():
                    print(f"Falha na base (estado {i})")
                    print("CE: ", solver.get_model())
                    return False
                solver.pop()
                if i < k - 1:
                    solver.add_assertion(trans(states[i], states[i+1]))

        with Solver(name="z3") as solver:
            states = [declare(i) for i in range(k + 1)]

            for i in range(k):
                solver.add_assertion(trans(states[i], states[i+1]))
                solver.add_assertion(inv(states[i]))
            solver.add_assertion(Not(inv(states[k])))

            if solver.solve():
                print("Falha no passo indutivo")
                print("CE: ", solver.get_model())
                return False

        print("Propriedade válida")
        return True

    return (kinduction_always,)


@app.cell
def _(Bmax, W, declare, kinduction_always, mk_init, mk_stronger_inv, trans):
    kinduction_always(declare, mk_init(Bmax(W)), trans, mk_stronger_inv(Bmax(W)), 3)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Prova para qualquer w

    Para provar o resultado para todos os $w$ pares de uma só vez, usa-se `Int` com um parâmetro $h = 2^{w/2}$, de modo que $2^w = h^2$ e $B_{\max} = (h-1)^2$. A prova vale para qualquer $h \ge 2$, logo para todos os $w$ pares. Como aparecem produtos de variáveis, é aritmética não linear.
    """)
    return


@app.cell
def _(
    And,
    BODY,
    ERROR,
    Equals,
    FALSE,
    GE,
    GT,
    INT,
    Int,
    Ite,
    LE,
    LOOP,
    LT,
    Not,
    Or,
    STOP,
    SUM,
    Symbol,
    Times,
):
    def declare_h(i):
        state = {}
        state['pc'] = Symbol('pc'+str(i), INT)
        for v in ['h', 'n', 'r', 's', 't']:
            state[v] = Symbol(v.upper()+str(i), INT)
        return state

    def init_h(state):
        h, n = state['h'], state['n']
        return And(GE(h, Int(2)), Equals(state['pc'], LOOP),
                   GE(n, Int(0)), LT(n, Times(h - Int(1), h - Int(1))),
                   Equals(state['r'], Int(0)), Equals(state['s'], Int(1)), Equals(state['t'], Int(1)))

    def trans_h(curr, prox):
        h, n, r, s, t = curr['h'], curr['n'], curr['r'], curr['s'], curr['t']
        ovf_h = GE(s + t, Times(h, h))
        igual = lambda vs: And([Equals(prox[v], curr[v]) for v in vs])
        t01 = And(Equals(curr['pc'], LOOP), LE(s, n), Equals(prox['pc'], BODY), igual(['h', 'n', 'r', 's', 't']))
        t03 = And(Equals(curr['pc'], LOOP), GT(s, n), Equals(prox['pc'], STOP), igual(['h', 'n', 'r', 's', 't']))
        t12 = And(Equals(curr['pc'], BODY), Equals(prox['pc'], SUM),
                  Equals(prox['r'], r + Int(1)), Equals(prox['t'], t + Int(2)), igual(['h', 'n', 's']))
        t24 = And(Equals(curr['pc'], SUM), ovf_h, Equals(prox['pc'], ERROR), igual(['h', 'n', 'r', 's', 't']))
        t20 = And(Equals(curr['pc'], SUM), Not(ovf_h), Equals(prox['pc'], LOOP),
                  Equals(prox['s'], s + t), igual(['h', 'n', 'r', 't']))
        return Or(t01, t03, t12, t24, t20)

    def stronger_inv_h(state):
        pc, h, n, r, s, t = [state[v] for v in ['pc', 'h', 'n', 'r', 's', 't']]
        quadrado = lambda x: Times(x, x)
        return And(
            GE(h, Int(2)), GE(n, Int(0)), LT(n, quadrado(h - Int(1))), GE(r, Int(0)),
            Equals(t, Times(Int(2), r) + Int(1)),
            Ite(Equals(pc, LOOP), And(Equals(s, quadrado(r + Int(1))), LE(quadrado(r), n)),
            Ite(Equals(pc, BODY), And(Equals(s, quadrado(r + Int(1))), LE(s, n)),
            Ite(Equals(pc, SUM),  And(Equals(s, quadrado(r)), LE(s, n)),
            Ite(Equals(pc, STOP), And(Equals(s, quadrado(r + Int(1))), LE(quadrado(r), n), LT(n, s)),
                FALSE())))))

    return declare_h, init_h, stronger_inv_h, trans_h


@app.cell
def _(declare_h, induction_always, init_h, stronger_inv_h, trans_h):
    induction_always(declare_h, init_h, trans_h, stronger_inv_h)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea 4 — Terminação (look-ahead)

    **Variante.** $V = 0$ nos locais finais (`stop` ou `error`) e $V = 2^w - s$ nos outros. É sempre um natural, porque $s < 2^w$.

    **Invariante auxiliar.** $t$ é ímpar: começa em 1 e soma-se sempre 2, o que não muda o bit menos significativo, mesmo com *overflow*. Logo $t \neq 0$, e cada soma $s := s + t$ sem *overflow* aumenta $s$ estritamente.

    **Look-ahead.** A partir de qualquer estado que satisfaz o invariante, ao fim de $k$ transições $V$ diminui ou chega a 0. Com $k = 1$ e $k = 2$ falha, porque as transições `loop → body` e `body → sum` não mudam $s$; com $k = 3$ (uma volta completa do ciclo) é válido. Como $V$ é um natural que diminui pelo menos a cada 3 passos até chegar a 0, o programa termina sempre. O look-ahead parte de qualquer estado com $t$ ímpar, por isso vale para todos os valores de $n$; no `init` usa-se $B = 2^w - 1$, o maior valor representável em $w$ bits.
    """)
    return


@app.cell
def _(BV, BVExtract, BVToNatural, ERROR, Equals, Int, Ite, Or, STOP, W):
    def t_impar(state):
        return Equals(BVExtract(state['t'], 0, 0), BV(1, 1))

    def terminou(state):
        return Or(Equals(state['pc'], STOP), Equals(state['pc'], ERROR))

    def V(state):
        return Ite(terminou(state), Int(0), Int(2**W) - BVToNatural(state['s']))

    return V, t_impar


@app.cell
def _(And, Equals, Int, Not, Or, Solver):
    def k_lookahead(declare, inv, trans, V, k):
        with Solver(name="z3") as solver:
            states = [declare(i) for i in range(k+1)]
            solver.add_assertion(inv(states[0]))

            transitions = [trans(states[i], states[i+1]) for i in range(k)]
            chain = And(transitions)

            decreases = Or(
                V(states[-1]) < V(states[0]),
                Equals(V(states[-1]), Int(0))
            )

            solver.add_assertion(And(chain, Not(decreases)))
            if solver.solve():
                print("Variante não decresceu em k iterações")
                print("CE: ", solver.get_model())
                return False

            print("Variante Válido")
            return True

    return (k_lookahead,)


@app.cell
def _(W, declare, induction_always, mk_init, t_impar, trans):
    induction_always(declare, mk_init(2**W - 1), trans, t_impar)
    return


@app.cell
def _(V, declare, k_lookahead, t_impar, trans):
    for _k in [1, 2, 3]:
        print(f"k = {_k}:", end=" ")
        k_lookahead(declare, t_impar, trans, V, _k)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Ferramentas usadas
    - [Claude](https://claude.ai/share/4a82919e-62c0-4f29-8d60-e5238d13c108)
    - Código desenvolvido nas aulas práticas
    """)
    return


if __name__ == "__main__":
    app.run()
