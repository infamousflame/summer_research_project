# The Certificate Width Conjecture

**Theorem (Certificate Width Conjecture).** For every language $L\subseteq\{0,1\}^*$ and every $n\in\mathbb N$,

$$D^{\mathrm{wid}}(L)(n)\le \mathsf C_0(L_n)+\mathsf C_1(L_n)-1.$$

We will also prove

$$D^{\mathrm{wid}}(L)(n)\le \min\{\mathsf C_0(L_n),\mathsf C_1(L_n)\}+1.$$

The idea is to look for a certificate by changing which positions we remember. The difficulty is knowing where to resume the search after forgetting a bit. We arrange the search so that the set of positions currently remembered tells us exactly where we are.

---

## 0. Conventions

We use the deterministic model of `QueryModel/deterministic.md` and the certificate complexity of `QueryModel/nondeterministic.md`. Fix $L$ and $n$. Write $[n]=\{0,\ldots,n-1\}$, $L_n=L\cap\{0,1\}^n$, and abbreviate $\mathsf C_b(L_n)$ to $\mathsf C_b$ for $b\in\{0,1\}$.

A **state** $S$ is a partial assignment of bits to positions in $[n]$. Its domain $\operatorname{dom}(S)$ is the set of positions remembered, and $|S|=|\operatorname{dom}(S)|$. We write $x\models S$ if $x$ agrees with $S$ at every remembered position.

A deterministic algorithm starts in the empty state. Its next action is a function of the current state alone. It may query an unremembered position, forget a remembered position, accept or reject. On input $x$, querying $i$ stores $x_i$. Thus $x\models S$ throughout the run, since a query adds a correct bit and a forget removes a constraint.

The **width** of a run is the largest number of positions remembered at any one time. $D^{\mathrm{wid}}(L)(n)$ is the minimum, over algorithms deciding $L_n$, of their worst-case width. A deciding algorithm must halt with the correct answer on every input.

A **1-certificate** is a state $\sigma$ such that every $y\models\sigma$ lies in $L_n$. A **0-certificate** is defined similarly with $y\notin L_n$. A certificate for $x$ must also be consistent with $x$. The full assignment to $x$ is always a certificate for $x$, so a minimum-size certificate exists. Write its size as $\mathsf C_x(L_n)$. Then

$$\mathsf C_1=\max_{x\in L_n}\mathsf C_x(L_n),\qquad
\mathsf C_0=\max_{x\notin L_n}\mathsf C_x(L_n).$$

An empty maximum is $0$. Subtraction in the theorem is truncated at $0$, so a constant slice with $\mathsf C_0=\mathsf C_1=0$ has right-hand side $0$.

## 1. A path through the domains

A **path** is a finite sequence $P=(D_0,\ldots,D_m)$ of sets of positions in which each step adds or removes exactly one position. It is **simple** if no set occurs twice. We say $P$ **covers** $B$ if $B\subseteq D_j$ for some $j$. It is enough to remember all positions of $B$ simultaneously. Remembering other positions at the same time does no harm.

**Lemma 1.** For every $U\subseteq[n]$ there is an endpoint $E\subseteq U$ such that, for every $k\ge 0$, there is a simple path $P(U,k)$ satisfying the following conditions.

1. It starts at $\emptyset$ and ends at $E$.
2. Every domain on the path is a subset of $U$ of size at most $k+1$.
3. It covers every $B\subseteq U$ of size at most $k$.

The order of the quantifiers matters. We choose the same endpoint for every $k$, so that two paths built with different budgets can be joined.

_Proof._ Induct on $|U|$, proving the statement for all $k$ together.

If $U=\emptyset$, take $E=\emptyset$ and use the one-term path $(\emptyset)$ for every $k$. The only set to cover is $\emptyset$.

For the induction step, suppose the lemma holds for $U$, with endpoint $E$. Take $i\notin U$. We will use $\{i\}$ as the endpoint for $U\cup\{i\}$.

If $k=0$, take the path $\emptyset,\{i\}$. The only required set is $\emptyset$, and the width budget is one. The second term gives us the required endpoint.

If $k\ge 1$, use the induction hypothesis twice. Write

$$P(U,k)=(D_0,\ldots,D_r),\qquad P(U,k-1)=(F_0,\ldots,F_s).$$

Both paths start at $\emptyset$ and end at $E$. Form the new path

$$D_0,\ldots,D_r,\quad F_s\cup\{i\},F_{s-1}\cup\{i\},\ldots,F_0\cup\{i\}.$$

In words, follow the first path, add $i$, then follow the second path backwards while keeping $i$ throughout. We check each property.

- **Endpoints and steps.** The first domain is $\emptyset$ and the last is $\{i\}$. At the join we go from $E$ to $E\cup\{i\}$, a single addition. Reversing a path interchanges additions and removals. Adding $i$ to every domain of the reversed path preserves each step, since the position changed belongs to $U$.
- **Simplicity.** The first part is simple by induction. In the second part, deleting $i$ recovers the original domains in reverse order, so these are distinct too. No domain in the first part contains $i$, and every domain in the second part does.
- **Width.** All domains lie in $U\cup\{i\}$. The first part uses at most $k+1$ positions. Each $F_j$ has size at most $(k-1)+1=k$, leaving room for $i$.
- **Coverage.** Let $B\subseteq U\cup\{i\}$ have size at most $k$. If $i\notin B$, the first part covers $B$. Otherwise $B\setminus\{i\}$ has size at most $k-1$ and lies in $U$. Some $F_j$ contains it, so $F_j\cup\{i\}$ contains $B$.

This completes the induction. $\square$

**Example.** Add positions in the order $0,1,2$ and take $k=1$. The construction gives

$$\emptyset,\ \{0\},\ \{0,1\},\ \{1\},\ \{1,2\},\ \{2\}.$$

To get from $\{0\}$ to $\{1\}$ we first query position $1$, then forget position $0$. Forgetting $0$ first would return us to the empty state, where a deterministic algorithm would start over. The extra position lets us move on without repeating a domain.

## 2. Following a path with a deterministic algorithm

**Lemma 2.** Let $P=(D_0,\ldots,D_m)$ be a simple path starting at $\emptyset$, with $|D_j|\le w$ for all $j$. Suppose that for every $x\in L_n$ there is a 1-certificate $\sigma$ for $x$ whose domain is covered by $P$. Then $D^{\mathrm{wid}}(L)(n)\le w$.

_Proof._ Fix $P$. Define the transition function on a state $S$ as follows.

1. If $S$ is a 1-certificate, accept.
2. Otherwise, find the index $j$ for which $\operatorname{dom}(S)=D_j$. If there is no such index, reject. If $j=m$, reject.
3. If $D_{j+1}$ adds $i$ to $D_j$, query $i$. If it removes $i$ from $D_j$, forget $i$.

**Why this is a legal algorithm.** Simplicity makes $j$ unique whenever it exists. The path is fixed in the transition function, and $j$ is determined by $S$. No counter has to be carried from one step to the next. The certificate test also depends only on $S$ and the fixed slice $L_n$. For example, we can check whether all full assignments extending $S$ belong to $L_n$. The model places no charge on evaluating the transition function.

Each query asks for a position outside the current domain, and each forget removes a position inside it. Either action produces exactly the next domain, regardless of the input bit returned by a query. The rule for states off the path makes the transition function total. Such states are unreachable, since we start at $D_0$ and every non-halting step advances by one domain.

**Why containment suffices.** Suppose $x\models S$, and let $\sigma$ be a 1-certificate for $x$ with $\operatorname{dom}(\sigma)\subseteq\operatorname{dom}(S)$. For each $i\in\operatorname{dom}(\sigma)$,

$$\sigma(i)=x_i=S(i).$$

Thus every $y\models S$ also satisfies $y\models\sigma$, so $y\in L_n$. Consequently $S$ itself is a 1-certificate. This is why we can test the current state directly, without knowing which certificate the coverage hypothesis promises.

**Correctness.** If the algorithm accepts, $x$ is consistent with the accepting state, so $x\in L_n$. Conversely, fix $x\in L_n$ and choose $\sigma$ and $j$ with $\operatorname{dom}(\sigma)\subseteq D_j$. Unless we have accepted earlier, we reach $D_j$ and the preceding argument forces acceptance there. This includes $j=m$, since we test for acceptance before rejecting at the end. In particular, a positive input can never reach rejection. A negative input can never pass the certificate test, so it reaches the last domain and rejects.

**Halting and width.** Each non-halting step shortens the remaining path by one. There are at most $m$ such steps, and every state has size at most $w$. In the Lean model the state sequence continues after halting by repeating the final state. These repetitions do not increase the width. The algorithm therefore decides $L_n$ with worst-case width at most $w$. $\square$

**Corollary 3.** Suppose there is a fixed $U\subseteq[n]$ such that every $x\in L_n$ has a 1-certificate of size at most $k$ with domain contained in $U$. Then

$$D^{\mathrm{wid}}(L)(n)\le\min\{|U|,k+1\}.$$

_Proof._ Lemma 1 gives a path covering every such certificate domain. Each domain on the path has size at most $k+1$ and is contained in $U$, so its size is also at most $|U|$. Apply Lemma 2. $\square$

## 3. Searching for either kind of certificate

**Proposition 4.** $D^{\mathrm{wid}}(L)(n)\le\min\{\mathsf C_0,\mathsf C_1\}+1$.

_Proof._ For every $x\in L_n$, choose a minimum-size certificate for $x$. Its size is at most $\mathsf C_1$, and its domain lies in $[n]$. Corollary 3 with $U=[n]$ and $k=\mathsf C_1$ gives

$$D^{\mathrm{wid}}(L)(n)\le\mathsf C_1+1.$$

Apply the same argument to $\overline L$. A 1-certificate for the complement is a 0-certificate for $L_n$, so the resulting algorithm decides the complement with width at most $\mathsf C_0+1$. Swap its accept and reject actions. All queries, forgets and remembered states stay the same, so the width is unchanged. This gives

$$D^{\mathrm{wid}}(L)(n)\le\mathsf C_0+1.$$

Taking the smaller bound proves the proposition. $\square$

## 4. Certificates of size at most one

When $\mathsf C_0=\mathsf C_1=1$, Proposition 4 gives width at most two, while the conjecture asks for width at most one. We can save the extra position by restricting the search to a single, carefully chosen domain.

**Lemma 5.** The domains of any 1-certificate $\sigma$ and any 0-certificate $\tau$ intersect.

_Proof._ Suppose their domains were disjoint. Form an input $z$ using the bits of $\tau$ on its domain, the bits of $\sigma$ on its domain, and arbitrary bits elsewhere. Disjointness makes these instructions consistent. Then $z\models\sigma$ and $z\models\tau$, forcing both $z\in L_n$ and $z\notin L_n$. $\square$

**Lemma 6.** If $\mathsf C_1\le 1$, then $D^{\mathrm{wid}}(L)(n)\le\mathsf C_0+\mathsf C_1-1$.

_Proof._ Suppose first that the slice contains both a positive and a negative input. Fix one negative input $y$ and a minimum-size 0-certificate $\tau$ for $y$. Put $U=\operatorname{dom}(\tau)$. Then $|U|\le\mathsf C_0$.

For any positive input $x$, choose a minimum-size 1-certificate $\sigma$ for $x$. It has size at most one. By Lemma 5, its domain contains a position of $U$. That position must be its only position. Hence $\operatorname{dom}(\sigma)\subseteq U$.

The same $U$ works for **every** positive input, because we fixed $\tau$ before choosing $x$. We use only the positions of $\tau$. When the algorithm queries them, it reads the actual input bits, which may differ from the values in $\tau$.

Since at least one positive input exists, the argument also shows $\mathsf C_1=1$. Corollary 3 with $k=1$ now gives

$$D^{\mathrm{wid}}(L)(n)\le |U|\le\mathsf C_0=\mathsf C_0+\mathsf C_1-1.$$

If the slice is constant, we accept immediately when all inputs are positive and reject immediately when all are negative. This uses width zero. Equivalently, take $U=\emptyset$ and $k=0$ in Corollary 3. In the all-positive case the empty state is a 1-certificate, and in the all-negative case there are no positive inputs to cover. This also handles $n=0$, when the empty string is the only input. $\square$

## 5. Proof of the conjecture

_Proof._ If $\mathsf C_1\le 1$, apply Lemma 6. Otherwise $\mathsf C_1\ge 2$, so Proposition 4 gives

$$
\begin{aligned}
D^{\mathrm{wid}}(L)(n)
&\le \min\{\mathsf C_0,\mathsf C_1\}+1 \\
&\le \mathsf C_0+1 \\
&\le \mathsf C_0+\mathsf C_1-1.
\end{aligned}
$$

These cases exhaust all possibilities. $\square$

---

## 6. Correspondence with the Lean proof

The formalisation is in `CertificateWidth.lean`. The auxiliary results are in the `CertificateWidth` namespace.

| Argument | Lean declarations |
|---|---|
| Paths and the common endpoint (Lemma 1) | `Scan`, `join`, `exists_scan` |
| Choosing a legal action from the current state (Lemma 2) | `Advance`, `advance_exists`, `next_action`, `Follows`, `compile` |
| Recognising a certificate inside the current domain | `Hit`, `Hit.certifies` |
| Correctness, halting and width | `Before`, `Correct`, `finish`, `follow`, `width_of_path` |
| Restricting the positions searched (Corollary 3) | `width_of_cover` |
| Searching either polarity (Proposition 4) | `width_le_cert1_add_one`, `width_le_min_add_one` |
| Intersecting certificates and the small case (Lemmas 5–6) | `overlap`, `width_of_small_cert1` |
| Final theorem | `certificate_width_conjecture` |
