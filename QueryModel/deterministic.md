# The Deterministic Query Model

This document formalises the deterministic query model. It defines four resource measures (queries, forgets, time and width) and relates query complexity to standard decision-tree complexity.

---

## 0. Conventions

- $\mathbb{N}=\{0,1,2,\dots\}$. For $n\in\mathbb{N}$, $[n]=\{i\in\mathbb{N}:i<n\}$. Inputs $x\in\{0,1\}^n$ are indexed $x_0,\dots,x_{n-1}$.
- A **language** is $L\subseteq\{0,1\}^*$. Write $L_n=L\cap\{0,1\}^n$ and $\overline{L}$ for the complement.
- Partial functions are identified with their graphs (sets of pairs) where convenient. For a partial function $S$ and a set $I$, $S\restriction_I$ is the restriction of $S$ to $\operatorname{dom}(S)\cap I$.
- Everything is indexed by the input length $n$, which is suppressed when clear. A number $s$ used as a bound may be a function $s(n)$.

**Naming convention.** A complexity measure is written $X^{\mathrm{res}}$, where the **main symbol** $X$ names the _model variant_ and the **superscript** names the _resource_ being counted. Here the only variant is deterministic, $X=D$. Later variants can then take their own main symbol (for example $N$, $R$, $Q$) and reuse the same resource superscripts. The resource superscripts are:

|Superscript|Resource|
|---|---|
|$\mathrm{qry}$|queries|
|$\mathrm{fgt}$|forgets|
|$\mathrm{tim}$|time (queries + forgets)|
|$\mathrm{wid}$|width (maximum number of remembered bits)|

A subscript $s$ is a **width bound**, as in $D^{\mathrm{qry}}_s$.

## 1. Objects

### States

A **state** on $n$ bits is a partial function $S:[n]\rightharpoonup\{0,1\}$. Write $|S|=|\operatorname{dom}(S)|$.

- $\Sigma_n^{\le s}=\{S:|S|\le s\}$, and $\Sigma_n=\Sigma_n^{\le n}$.
- The **empty state** is $\emptyset$.
- An input $x\in\{0,1\}^n$ is **consistent** with $S$, written $x\models S$, iff $x_i=S(i)$ for all $i\in\operatorname{dom}(S)$.

### Actions

$$\mathrm{Act}_n=\{\text{query}(i):i\in[n]\}\cup\{\text{forget}(i):i\in[n]\}\cup\{\text{accept},\text{reject}\}.$$

The actions **applicable** at $S$ are

$$\mathrm{Act}_n(S)=\{\text{query}(i):i\in[n]\setminus\operatorname{dom}(S)\}\cup\{\text{forget}(i):i\in\operatorname{dom}(S)\}\cup\{\text{accept},\text{reject}\}.$$

For an input $x$, a state $S$ and a non-halting action $a\in\mathrm{Act}_n(S)$, the **successor** $a\cdot_x S$ is

$$\text{query}(i)\cdot_x S=S\cup\{(i,x_i)\},\qquad \text{forget}(i)\cdot_x S=S\restriction_{\operatorname{dom}(S)\setminus\{i\}}.$$

## 2. Deterministic algorithms

An **algorithm on $n$ bits** is a function $\delta_n:\Sigma_n\to\mathrm{Act}_n$ with $\delta_n(S)\in\mathrm{Act}_n(S)$ for all $S$. Its only memory is the current state; $n$ is built into $\delta_n$. A **family** is a sequence $A=(\delta_n)_n$; it is **uniform** iff $(n,S)\mapsto\delta_n(S)$ is computable. The cost of evaluating $\delta_n$ is not charged by any measure.

### Running an algorithm

The **trace** of $\delta=\delta_n$ on $x$ is $\tau_\delta(x)=(S_0,S_1,\dots)$ with $S_0=\emptyset$ and $S_{t+1}=\delta(S_t)\cdot_x S_t$ as long as $\delta(S_t)\notin\{\text{accept},\text{reject}\}$. It stops at the least $t$ with $\delta(S_t)\in\{\text{accept},\text{reject}\}$, if there is one; otherwise it is infinite. The **output** is $\delta(x)=1$ if the trace is finite and ends in accept, $0$ if it ends in reject, and $\bot$ if the trace is infinite.

**Counters.** For a finite trace ending at index $T$: $\delta(x).\mathrm{tim}=T$; $\delta(x).\mathrm{qry}$ and $\delta(x).\mathrm{fgt}$ are the numbers of steps $t<T$ at which $\delta(S_t)$ is a query, respectively a forget. For an infinite trace these are the (possibly infinite) corresponding counts. Also $\delta(x).\mathrm{wid}=\sup_t|S_t|$ and $\delta(x).S_t=S_t$. Counters are named after the measures of §4, and $\delta(x).\mathrm{tim}=\delta(x).\mathrm{qry}+\delta(x).\mathrm{fgt}$.

### Basic lemmas

**Lemma 1 (consistency).** Every state $S_t$ in a trace on $x$ satisfies $x\models S_t$. A query step increases $|S|$ by one, a forget step decreases it by one.

_Proof._ Induction on $t$. A query adds $(i,x_i)$ with $i\notin\operatorname{dom}(S_t)$; a forget removes a remembered bit. $\square$

**Lemma 2 (halting criterion).** The trace on $x$ is infinite iff some state occurs twice in it. A finite trace has pairwise distinct states.

_Proof._ $S_{t+1}$ is a function of $S_t$ and $x$, so a repeated state makes the trace periodic. Conversely an infinite trace lies in the finite set $\{S:x\models S\}$, so some state repeats. $\square$

**Lemma 3 (step bound).** If $\delta$ halts on $x$ and $w=\delta(x).\mathrm{wid}$, then $\delta(x).\mathrm{tim}\le\sum_{k=0}^{w}\binom nk-1$, hence also $\delta(x).\mathrm{qry}$ obeys this bound.

_Proof._ A state consistent with $x$ is determined by its domain, so at most $\sum_{k\le w}\binom nk$ states are available; by Lemma 2 the $\delta(x).\mathrm{tim}+1$ trace states are distinct. $\square$

## 3. Correctness

$\delta$ **decides $L_n$** iff $\delta(x)=\mathbf{1}[x\in L]$ for every $x\in\{0,1\}^n$ (so it must answer correctly **and** halt). A family $A$ **decides $L$** iff each $\delta_n$ decides $L_n$. Write $\operatorname{decides}(\delta,L_n)$ and $\operatorname{decides}(A,L)$.

## 4. Complexity measures

Fix $n$ and $\delta=\delta_n$. Maxima are over $x\in\{0,1\}^n$; a quantity is $\infty$ if infinite for some $x$.

|Measure|Symbol|Definition|
|---|---|---|
|Query complexity|$D^{\mathrm{qry}}(\delta)$|$\max_x\delta(x).\mathrm{qry}$|
|Forget complexity|$D^{\mathrm{fgt}}(\delta)$|$\max_x\delta(x).\mathrm{fgt}$|
|Time complexity|$D^{\mathrm{tim}}(\delta)$|$\max_x\delta(x).\mathrm{tim}$|
|Width|$D^{\mathrm{wid}}(\delta)$|$\max_x\delta(x).\mathrm{wid}=\max_x\sup_t\lvert S_t\rvert$|

- $D^{\mathrm{wid}}(\delta)\le n$ always (even for non-halting $\delta$); $D^{\mathrm{qry}},D^{\mathrm{fgt}},D^{\mathrm{tim}}$ may be $\infty$.
- $D^{\mathrm{qry}}$ counts every query, including re-queries after a forget.
- $D^{\mathrm{tim}}(\delta)\le D^{\mathrm{qry}}(\delta)+D^{\mathrm{fgt}}(\delta)$ (the per-input counts satisfy $\mathrm{tim}=\mathrm{qry}+\mathrm{fgt}$, but the maxima need not be attained at the same $x$).

### Width-bounded complexity

$\delta$ is **$s$-bounded** iff $D^{\mathrm{wid}}(\delta)\le s$. Such a $\delta$ is determined by its restriction to $\Sigma_n^{\le s}$, on which no query is used at states of size $s$.

For $\mathrm{res}\in\{\mathrm{qry},\mathrm{fgt},\mathrm{tim}\}$ and a language $L$,

$$D^{\mathrm{res}}_s(L)(n)=\min\{D^{\mathrm{res}}(\delta):\operatorname{decides}(\delta,L_n),\ D^{\mathrm{wid}}(\delta)\le s\}\in\mathbb{N}\cup\{\infty\},\qquad\min\emptyset=\infty,$$

and the unrestricted versions, and the width of a language, are

$$D^{\mathrm{res}}(L)(n)=D^{\mathrm{res}}_n(L)(n),\qquad D^{\mathrm{wid}}(L)(n)=\min\{D^{\mathrm{wid}}(\delta):\operatorname{decides}(\delta,L_n)\}.$$

The minima are taken separately for each resource. The map $s\mapsto D^{\mathrm{qry}}_s(L)(n)$ is non-increasing, is $\infty$ for $s<D^{\mathrm{wid}}(L)(n)$, and is constant for $s\ge D^{\mathrm{qry}}(L)(n)$. It is the **query/width tradeoff curve** of $L_n$.

### Relation to standard query complexity

Let $\mathrm{DT}(L_n)$ be the usual decision-tree complexity of $L_n$.

**Proposition 4.**

1. $D^{\mathrm{qry}}(L)(n)=\mathrm{DT}(L_n)$.
2. $D^{\mathrm{wid}}(L)(n)\le D^{\mathrm{qry}}(L)(n)$.
3. $D^{\mathrm{qry}}_s(L)(n)=D^{\mathrm{qry}}(L)(n)$ for every $s\ge D^{\mathrm{qry}}(L)(n)$.
4. For every deciding $\delta$ of width $w$: $D^{\mathrm{qry}}(\delta)\le\sum_{k\le w}\binom nk-1$.

_Proof sketch._ ($\ge$ in 1) Unroll the runs of a deciding $\delta$ into a tree whose nodes are states, branching on queried bits and with forget nodes having one child. Contracting forget nodes and discarding repeated queries along a path gives a decision tree of depth at most $D^{\mathrm{qry}}(\delta)$ computing $\mathbf 1_{L_n}$. ($\le$ in 1, and 2, 3) Given a tree of depth $d$, let $\delta$ never forget: the state (the set of answers so far) determines the current node by replaying the tree on the stored answers, so $\delta$ queries the node's bit or accepts/rejects at a leaf. It has $D^{\mathrm{qry}}=D^{\mathrm{wid}}\le d$. (4) is Lemma 3 with $\mathrm{qry}\le\mathrm{tim}$. $\square$

With unbounded width the model is therefore exactly ordinary deterministic query complexity; the new content is the regime $s<D^{\mathrm{qry}}(L)(n)$, where forgetting is forced.