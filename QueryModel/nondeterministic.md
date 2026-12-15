# The Nondeterministic Query Model

This document formalises the nondeterministic query model. It extends [`deterministic.md`](deterministic.md), defines the same four resource measures (queries, forgets, time and width), and relates nondeterministic query complexity to standard certificate complexity.

---

## 0. Conventions

All conventions of `deterministic.md` §0 apply. The main symbol of this variant is $N$, and the resource superscripts $\mathrm{qry},\mathrm{fgt},\mathrm{tim},\mathrm{wid}$ and the width-bound subscript $s$ keep their meanings. In addition:

- $\min\emptyset=\infty$. A maximum over an empty set of inputs is $0$.
- $\mathcal P^+(X)$ is the set of nonempty subsets of $X$.

## 1. Objects

**States** ($S$, $\Sigma_n$, $\Sigma_n^{\le s}$, $\emptyset$, $x\models S$) and **actions** ($\mathrm{Act}_n$, $\mathrm{Act}_n(S)$, the successor $a\cdot_x S$) are exactly those of `deterministic.md` §1.

## 2. Nondeterministic algorithms

An **algorithm on $n$ bits** is a function $\Delta_n:\Sigma_n\to\mathcal P^+(\mathrm{Act}_n)$ with $\Delta_n(S)\subseteq\mathrm{Act}_n(S)$ for all $S$. Its only memory is the current state; $n$ is built into $\Delta_n$. A **family** is a sequence $A=(\Delta_n)_n$; it is **uniform** iff the map $(n,S)\mapsto\Delta_n(S)$, with its value given as a finite set, is computable. The cost of evaluating $\Delta_n$, and of choosing among its actions, is not charged by any measure.

A **deterministic** algorithm $\delta_n$ is identified with the algorithm $S\mapsto\{\delta_n(S)\}$.

### Running an algorithm

A **run** of $\Delta=\Delta_n$ on $x$ is a sequence $\rho=(S_0,a_0,S_1,a_1,\dots)$ with $S_0=\emptyset$, $a_t\in\Delta(S_t)$, and $S_{t+1}=a_t\cdot_x S_t$ whenever $a_t\notin\{\text{accept},\text{reject}\}$. A run either is **finite**, ending at the first index $T$ with $a_T\in\{\text{accept},\text{reject}\}$, or is infinite. It is **accepting** iff it is finite and $a_T=\text{accept}$. Write $\mathrm{Run}_\Delta(x)$ for the set of runs and $\mathrm{Acc}_\Delta(x)$ for the set of accepting runs.

The **output** is $\Delta(x)=1$ if $\mathrm{Acc}_\Delta(x)\ne\emptyset$, and $0$ otherwise. There is no output $\bot$: rejecting runs and infinite runs simply fail to accept.

**Run counters.** For a finite run $\rho$ ending at index $T$: $\rho.\mathrm{tim}=T$; $\rho.\mathrm{qry}$ and $\rho.\mathrm{fgt}$ are the numbers of steps $t<T$ at which $a_t$ is a query, respectively a forget; $\rho.\mathrm{wid}=\max_{t\le T}|S_t|$. Thus $\rho.\mathrm{tim}=\rho.\mathrm{qry}+\rho.\mathrm{fgt}$.

**Input counters.** For $\mathrm{res}\in\{\mathrm{qry},\mathrm{fgt},\mathrm{tim},\mathrm{wid}\}$,

$$\Delta(x).\mathrm{res}=\min\{\rho.\mathrm{res}:\rho\in\mathrm{Acc}_\Delta(x)\}\in\mathbb N\cup\{\infty\}.$$

It is finite iff $\Delta(x)=1$. The minima are taken separately for each resource, so different resources may be minimised by different runs. In particular $\Delta(x).\mathrm{tim}\ge\Delta(x).\mathrm{qry}+\Delta(x).\mathrm{fgt}$, possibly strictly.

### Basic lemmas

**Lemma 1 (consistency).** Every state $S_t$ in a run on $x$ satisfies $x\models S_t$. A query step increases $|S|$ by one, a forget step decreases it by one.

_Proof._ As for Lemma 1 of `deterministic.md`. $\square$

**Lemma 2 (loop removal).** For every $\rho\in\mathrm{Acc}_\Delta(x)$ there is a $\rho'\in\mathrm{Acc}_\Delta(x)$ whose states are pairwise distinct and with $\rho'.\mathrm{res}\le\rho.\mathrm{res}$ for all four resources.

_Proof._ If $S_i=S_j$ with $i<j\le T$, delete $(S_i,a_i,\dots,S_{j-1},a_{j-1})$ from $\rho$. What remains is an accepting run, because the choices available and the successor depend only on the current state, the action and $x$. Its steps and states are among those of $\rho$, so no counter increases. The run gets shorter, so repeating this terminates. $\square$

Unlike in the deterministic case (Lemma 2 there), a repeated state does not imply that a run is infinite.

**Lemma 3 (step bound).** If $\Delta(x)=1$ and $w=\Delta(x).\mathrm{wid}$, then $\Delta(x).\mathrm{tim}\le\sum_{k=0}^{w}\binom nk-1$, hence also $\Delta(x).\mathrm{qry}$ and $\Delta(x).\mathrm{fgt}$ obey this bound.

_Proof._ Take an accepting run of width $w$ and apply Lemma 2. A state consistent with $x$ is determined by its domain, so the run's distinct states number at most $\sum_{k\le w}\binom nk$. $\square$

**Lemma 4 (run certificates).** For $\rho\in\mathrm{Acc}_\Delta(x)$ let $\kappa(\rho)=\bigcup_{t\le T}S_t$. Then $\kappa(\rho)$ is a partial function with $x\models\kappa(\rho)$, $\rho.\mathrm{wid}\le|\kappa(\rho)|\le\rho.\mathrm{qry}$, and every $y\models\kappa(\rho)$ has $\rho\in\mathrm{Acc}_\Delta(y)$.

_Proof._ By Lemma 1 all $S_t$ are restrictions of the graph of $x$, so their union is one too. Each position in the union was added by at least one query step, giving $|\kappa(\rho)|\le\rho.\mathrm{qry}$; the width bound is immediate. If $y\models\kappa(\rho)$, every query step $\text{query}(i)$ of $\rho$ has $y_i=x_i$, so by induction on $t$ the same states and actions form a run on $y$. $\square$

Note that $\kappa(\rho)$ is the set of all bits _ever_ seen along the run. It may be much larger than any single state.

## 3. Correctness

$\Delta$ **decides $L_n$** iff $\Delta(x)=\mathbf 1[x\in L]$ for every $x\in\{0,1\}^n$. Equivalently, it is both

- **complete:** every $x\in L_n$ has at least one accepting run, and
- **sound:** no $x\in\{0,1\}^n\setminus L_n$ has an accepting run.

Halting is **not** required of every run. A family $A$ **decides $L$** iff each $\Delta_n$ decides $L_n$. Write $\operatorname{decides}(\Delta,L_n)$ and $\operatorname{decides}(A,L)$.

Acceptance is one-sided: swapping accept and reject does **not** in general give an algorithm for $\overline L$.

## 4. Complexity measures

Fix $n$ and $\Delta=\Delta_n$. Maxima are over the **accepted** inputs $x\in\{0,1\}^n$, i.e. those with $\Delta(x)=1$.

|Measure|Symbol|Definition|
|---|---|---|
|Query complexity|$N^{\mathrm{qry}}(\Delta)$|$\max_x\Delta(x).\mathrm{qry}$|
|Forget complexity|$N^{\mathrm{fgt}}(\Delta)$|$\max_x\Delta(x).\mathrm{fgt}$|
|Time complexity|$N^{\mathrm{tim}}(\Delta)$|$\max_x\Delta(x).\mathrm{tim}$|
|Width|$N^{\mathrm{wid}}(\Delta)$|$\max_x\Delta(x).\mathrm{wid}$|

- All four are always finite, and $N^{\mathrm{wid}}(\Delta)\le n$.
- $N^{\mathrm{qry}}$ counts every query, including re-queries after a forget.
- $N^{\mathrm{tim}}(\Delta)$ and $N^{\mathrm{qry}}(\Delta)+N^{\mathrm{fgt}}(\Delta)$ are not comparable through a per-input identity, since the three per-input minima may come from different runs.

### Width-bounded complexity

$\Delta$ is **$s$-bounded** iff $|S_t|\le s$ for every state of **every** run on every $x\in\{0,1\}^n$, accepting or not.

This is stronger than $N^{\mathrm{wid}}(\Delta)\le s$, which only asks each accepted input to have _some_ accepting run of width at most $s$. Lemma 5 shows that the difference does not matter after pruning.

**Lemma 5 (pruning).** Given $\Delta$ and $s$, define $\Delta^{\le s}(S)$ by removing all queries from $\Delta(S)$ when $|S|\ge s$, and setting it to $\{\text{reject}\}$ if nothing remains. Then $\Delta^{\le s}$ is $s$-bounded and, for every $x$,

$$\mathrm{Acc}_{\Delta^{\le s}}(x)=\{\rho\in\mathrm{Acc}_\Delta(x):\rho.\mathrm{wid}\le s\}.$$

_Proof._ No query is made at a state of size $s$, so $\Delta^{\le s}$ is $s$-bounded. An accepting run of $\Delta^{\le s}$ uses only actions of $\Delta$ (an added reject cannot occur in it), so it is an accepting run of $\Delta$ of width at most $s$. Conversely, an accepting run of $\Delta$ of width at most $s$ never queries at size $s$ or more, so all its actions survive. $\square$

Consequently, if $\Delta$ decides $L_n$ and $N^{\mathrm{wid}}(\Delta)\le s$, then $\Delta^{\le s}$ is an $s$-bounded algorithm deciding $L_n$.

For $\mathrm{res}\in\{\mathrm{qry},\mathrm{fgt},\mathrm{tim}\}$ and a language $L$,

$$N^{\mathrm{res}}_s(L)(n)=\min\{N^{\mathrm{res}}(\Delta):\operatorname{decides}(\Delta,L_n),\ \Delta\text{ is }s\text{-bounded}\}\in\mathbb N\cup\{\infty\},$$

and the unrestricted versions, and the width of a language, are

$$N^{\mathrm{res}}(L)(n)=N^{\mathrm{res}}_n(L)(n),\qquad N^{\mathrm{wid}}(L)(n)=\min\{N^{\mathrm{wid}}(\Delta):\operatorname{decides}(\Delta,L_n)\}.$$

The minima are taken separately for each resource. The map $s\mapsto N^{\mathrm{qry}}_s(L)(n)$ is non-increasing, is $\infty$ for $s<N^{\mathrm{wid}}(L)(n)$ (by the definitions), is finite for $s\ge N^{\mathrm{wid}}(L)(n)$ (by Lemma 5), and is constant for $s\ge N^{\mathrm{qry}}(L)(n)$ (by Proposition 6). It is the **nondeterministic query/width tradeoff curve** of $L_n$.

### Two-sided complexity

$N^{\mathrm{res}}_s(L)$ certifies membership only, and $N^{\mathrm{res}}_s(\overline L)$ certifies non-membership. The **two-sided** measures are, for all four resources (with no subscript for width),

$$C^{\mathrm{res}}_s(L)(n)=\max\{N^{\mathrm{res}}_s(L)(n),\ N^{\mathrm{res}}_s(\overline L)(n)\},$$

and similarly $C^{\mathrm{res}}(L)(n)$. The two sides may use different algorithms. $C$ is a quantity derived from the variant $N$, not a separate model.

### Relation to standard certificate complexity

A **1-certificate** for $L_n$ is a state $\sigma$ such that every $y\models\sigma$ lies in $L_n$; it is a certificate **for $x$** if also $x\models\sigma$. A **0-certificate** is a 1-certificate for the complement. For $x\in\{0,1\}^n$, let $\mathsf C_x(L_n)$ be the least $|\sigma|$ over certificates for $x$ (of the type matching $x$'s membership). Define

$$\mathsf C_1(L_n)=\max_{x\in L_n}\mathsf C_x(L_n),\qquad\mathsf C_0(L_n)=\max_{x\notin L_n}\mathsf C_x(L_n),\qquad\mathsf C(L_n)=\max\{\mathsf C_0(L_n),\mathsf C_1(L_n)\}.$$

**Proposition 6.**

1. $N^{\mathrm{qry}}(L)(n)=\mathsf C_1(L_n)$.
2. $N^{\mathrm{qry}}(\overline L)(n)=\mathsf C_0(L_n)$, hence $C^{\mathrm{qry}}(L)(n)=\mathsf C(L_n)$.
3. $N^{\mathrm{wid}}(L)(n)\le N^{\mathrm{qry}}(L)(n)$.
4. For every $s\ge\mathsf C_1(L_n)$: $N^{\mathrm{qry}}_s(L)(n)=N^{\mathrm{tim}}_s(L)(n)=\mathsf C_1(L_n)$ and $N^{\mathrm{fgt}}_s(L)(n)=0$.
5. For every $\Delta$ with $N^{\mathrm{wid}}(\Delta)=w$: $N^{\mathrm{qry}}(\Delta)\le\sum_{k\le w}\binom nk-1$.

_Proof._ Let $c=\mathsf C_1(L_n)$.

_Lower bound._ Let $\Delta$ decide $L_n$, let $x\in L_n$, and let $\rho\in\mathrm{Acc}_\Delta(x)$. By Lemma 4 and soundness, $\kappa(\rho)$ is a 1-certificate for $x$, so $\mathsf C_x(L_n)\le|\kappa(\rho)|\le\rho.\mathrm{qry}$. Hence $N^{\mathrm{qry}}(\Delta)\ge c$.

_Upper bound (guess and verify)._ Define

$$\Delta(S)=\begin{cases}\{\text{accept}\}&\text{if }S\text{ is a 1-certificate},\\\{\text{query}(i):i\notin\operatorname{dom}S\}&\text{if }S\text{ is not one and }|S|<c,\\\{\text{reject}\}&\text{otherwise.}\end{cases}$$

The middle set is nonempty since $c\le n$. Soundness is immediate. For completeness, take $x\in L_n$ and a smallest certificate $\sigma$ for $x$, and query the positions of $\sigma$ in any order. No proper restriction of $\sigma$ is a 1-certificate, so each of these queries is allowed, and the run then accepts at $\sigma$. It has $|\sigma|\le c$ queries, width $|\sigma|$ and no forgets, and $\Delta$ is $c$-bounded.

This gives 1, 3 and 4 (using $\mathrm{qry}\le\mathrm{tim}$), and 2 is 1 applied to $\overline L$. Finally, 5 follows from Lemma 3 applied to each accepted input. $\square$

With unbounded width the model is therefore exactly ordinary certificate complexity; the new content is the regime $s<\mathsf C_1(L_n)$, where an accepting run on some input is forced to forget.

### Relation to the deterministic model

**Proposition 7.** For all $s$, $n$ and $\mathrm{res}\in\{\mathrm{qry},\mathrm{fgt},\mathrm{tim}\}$:

1. $N^{\mathrm{res}}_s(L)(n)\le D^{\mathrm{res}}_s(L)(n)$ and $N^{\mathrm{res}}_s(\overline L)(n)\le D^{\mathrm{res}}_s(L)(n)$, hence $C^{\mathrm{res}}_s(L)(n)\le D^{\mathrm{res}}_s(L)(n)$.
2. $N^{\mathrm{wid}}(L)(n)\le D^{\mathrm{wid}}(L)(n)$ and $N^{\mathrm{wid}}(\overline L)(n)\le D^{\mathrm{wid}}(L)(n)$.

In particular $\mathsf C(L_n)\le\mathrm{DT}(L_n)$.

_Proof._ A deterministic $\delta$ deciding $L_n$ with width at most $s$ is an $s$-bounded nondeterministic algorithm deciding $L_n$, with one run per input, so its counters agree with the deterministic ones on accepted inputs. Swapping accept and reject in $\delta$ (valid because $\delta$ is deterministic and always halts) handles $\overline L$. $\square$

### Example: forced forgetting

Let $L_n=\{1^n\}$ (the AND function) with $n\ge2$. Then $\mathsf C_1(L_n)=n$ and $\mathsf C_0(L_n)=1$.

**Proposition 8.** $N^{\mathrm{wid}}(L)(n)=2$, and at width $2$

$$N^{\mathrm{qry}}_2(L)(n)=n,\qquad N^{\mathrm{fgt}}_2(L)(n)=n-2,\qquad N^{\mathrm{tim}}_2(L)(n)=2n-2.$$

_Proof._ _Upper bound._ Keep a sliding window: query $0$; then for $i=1,\dots,n-1$, query $i$ and, if $i<n-1$, forget $i-1$. Reject on reading a $0$, and accept once position $n-1$ has been read as $1$. The state determines the next action, so this is even deterministic. On $1^n$ it makes $n$ queries and $n-2$ forgets.

_Lower bound._ At width $1$, after Lemma 2 an accepting run visits $\emptyset$ once and so at most one nonempty state, hence sees at most one bit, contradicting Lemma 4 as $\mathsf C_1(L_n)\ge2$. At width $2$, a run accepting $1^n$ must query all $n$ positions (Lemma 4) and ends remembering at most $2$, so it has at least $n$ queries and $n-2$ forgets. $\square$

So the query count stays at $\mathsf C_1$ here, and the cost of the small width appears only in forgets and time.
