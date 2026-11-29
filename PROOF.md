# Proof

Throughout, $G$ is a finite abelian group of order $N$, and $K$ is a field in which $G$ is **admissible**: $N\ne0$ in $K$ and $K$ contains a primitive root of unity of order $\exp(G)$. The **character table** $F_G\in K^{\widehat G\times G}$ has entries $F_G(\chi,g)=\chi(g)$; it is the matrix of the Fourier transform of $G$ over $K$. Logarithms are to base $2$. For a matrix $M$, $\operatorname{supp}M$ is the number of nonzero entries.

A **layered linear circuit of depth $d$** for a matrix $A\in K^{O\times I}$ is a factorization $A=L_d L_{d-1}\cdots L_1$ with $L_1\in K^{V_1\times I}$, $L_s\in K^{V_s\times V_{s-1}}$, $L_d\in K^{O\times V_{d-1}}$. Its **wires** are the nonzero entries; $S_s=\operatorname{supp}L_s$ and $S=\sum_s S_s$. (Every linear circuit in which all input–output paths have length $d$ is of this form. Padding the node layers to a common size adds no wires, so the Lean statement takes $V_1=\dots=V_{d-1}=\mathrm{Fin}\,m$.)

## 0. The spectral input (OpenAI, *The logarithmic exponent of finite Fourier transforms*, Section 2)

For nonzero $M\in K^{R\times C}$ and $L,W\ge0$ let $P_M(L,W)$ be the price of the four-legged tensor of the diagonal operator $e_x\otimes e_y\mapsto M_{xy}\,e_x\otimes e_y$ placed at the corners of an $L\times W$ rectangle (row labels on the left side, column labels on the right side). For $s,c>0$ put
$$V_{s,c}(M)=2^{P_M(2s,2c)/(2(c+s))},\qquad V_{s,c}(0)=0 .$$
The paper proves (Theorem 2.1 and the companion paper on Euclidean geometry in the asymptotic spectrum of tensors, Theorem 1.1):

* **(P1) Subadditivity in the matrix** [eq. (2.2)]: $V_{s,c}(A+B)\le V_{s,c}(A)+V_{s,c}(B)$. (At the normalized rectangle $V_{s,c}$ is a spectral point, and a sum is a restriction of a direct sum.)
* **(P2) Collapsed sides** [eq. (2.3)]: $P_M(0,W)=W\log\operatorname{rank}M$ and $P_M(L,0)=L\log\operatorname{supp}M$.
* **(P3) Subadditivity in the placement** [Theorem 2.1(3)]: $P_M(L+l,W+w)\le P_M(L,W)+P_M(l,w)$.
* **(P4) The character table** [Theorem 2.2]: $P_{F_G}(L,W)=(L+\sqrt{L^2+W^2})\log N$.

All four are formalized in OpenAI's Lean library (commit `3344da5` of `github.com/openai/math`), whose declarations we use directly: `exists_rectangle_point` and `phasePointValue_add_le` (P1), `fourierPhasePrice_width_zero` / `_height_zero` (P2), `rectangleValue_support_bound` (P3 applied to the two collapsed rectangles), `fourier_rectanglePrice` / `fourier_rectangleValue` (P4), and `matrix_spectral_plane` with `tangentPlane_fourierPlaneLaws` (existence of the price over every field). The library proves these over every field, without passing to the algebraic closure.

## 1. The support–rank inequality

**Theorem S+.** If $F_G=\sum_{g} M_g$ (finitely many arbitrary matrices), then for every $0<\theta<1$
$$\sum_g \operatorname{supp}(M_g)^{\theta}\,\operatorname{rank}(M_g)^{1-\theta}\ \ge\ N^{e(\theta)},\qquad e(\theta)=\theta+\sqrt{1-2\theta+2\theta^2}.$$

*Proof.* Take $s,c>0$ with $c^2+s^2=1$ and $s/(c+s)=\theta$. For a nonzero $M$, (P3) splits the $2s\times2c$ rectangle into a $2s\times0$ and a $0\times2c$ rectangle, and (P2) evaluates them:
$$2(c+s)\log V_{s,c}(M)\le 2s\log\operatorname{supp}M+2c\log\operatorname{rank}M,$$
so $V_{s,c}(M)\le\operatorname{supp}(M)^{\theta}\operatorname{rank}(M)^{1-\theta}$ (trivially also for $M=0$). By (P1), $V_{s,c}(F_G)\le\sum_g V_{s,c}(M_g)$. By (P4), $V_{s,c}(F_G)=2^{(2s+2)\log N/(2(c+s))}=N^{(1+s)/(c+s)}$, and with $c^2+s^2=1$, $(1+s)/(c+s)=\theta+1/(c+s)=\theta+\sqrt{1-2\theta+2\theta^2}$. $\square$

## 2. Depth 2

**Corollary S1.** Every layered depth-2 linear circuit $F_G=UV$ has at least $2N^{(1+\sqrt2)/2}$ wires; $(1+\sqrt2)/2=1.2071\ldots$

*Proof.* $UV=\sum_k u_kv_k^{\mathsf T}$ (columns of $U$ times rows of $V$). The $k$-th term has rank $\le1$ and support $\alpha_k\beta_k$ with $\alpha_k=\operatorname{supp}u_k$, $\beta_k=\operatorname{supp}v_k$. Theorem S+ at $\theta=1/2$ gives $N^{(1+\sqrt2)/2}\le\sum_k\sqrt{\alpha_k\beta_k}\le\sum_k(\alpha_k+\beta_k)/2=(\operatorname{supp}U+\operatorname{supp}V)/2$. $\square$

## 3. Lemma G (grouping by degree classes; no spectral input)

Consider a layered circuit $A=L_d\cdots L_1$ with node layers $1,\dots,d-1$. A node $j$ of layer $t$ has in-degree $\mathrm{in}(j)$ (nonzero entries in its row of $L_t$) and out-degree $\mathrm{out}(j)$ (nonzero entries in its column of $L_{t+1}$). Its **class** is $(\lfloor\log\mathrm{in}(j)\rfloor,\lfloor\log\mathrm{out}(j)\rfloor)$ if both degrees are positive, and **dead** otherwise. Every degree is at most $S$, so there are at most $B^2$ live classes per layer, $B=\lfloor\log S\rfloor+1$.

A **group** $g$ prescribes one class $g_t$ for each node layer. Let $E_t(g)$ be the diagonal $0/1$ matrix selecting the nodes of layer $t$ of class $g_t$, and
$$M_g=L_d\,E_{d-1}(g)\,L_{d-1}\cdots E_1(g)\,L_1 .$$

**(G1)** $\sum_g M_g=A$, because $\sum_{a}E_t(a)=I$ in every layer.

**(G2)** If some $g_t$ is dead then $M_g=0$: each selected node of layer $t$ has a zero row in $L_t$ or a zero column in $L_{t+1}$.

**(G3)** If all $g_t=(a_t,b_t)$ are live and $c_t$ is the number of selected nodes in layer $t$, then
$$\operatorname{supp}(M_g)\cdot\operatorname{rank}(M_g)^{d-1}\ \le\ 2^d\,\prod_{s=1}^d S_s .$$

*Proof of (G3).* $\operatorname{rank}M_g\le c_t$ for every $t$ (the product passes through $E_t(g)$), so $\operatorname{rank}(M_g)^{d-1}\le\prod_t c_t$. A nonzero entry of $M_g$ needs a path of nonzero wires through selected nodes, so $\operatorname{supp}M_g$ is at most the number of such paths. Counting paths from the inputs, a selected node of layer $t$ is reached by at most $\prod_{s\le t}2^{a_s+1}$ paths (its in-degree is $<2^{a_t+1}$); the last layer adds a factor $\mathrm{out}(j)<2^{b_{d-1}+1}$ for each of the $c_{d-1}$ selected nodes. Hence
$$\operatorname{supp}(M_g)\le c_{d-1}\,2^{b_{d-1}+1}\prod_{t=1}^{d-1}2^{a_t+1}.$$
Every selected node has in-degree $\ge2^{a_t}$ and the in-wires of different nodes are different, so $c_t2^{a_t}\le S_t$; likewise $c_{d-1}2^{b_{d-1}}\le S_d$. Multiplying,
$$\operatorname{supp}(M_g)\operatorname{rank}(M_g)^{d-1}\le 2^{d}\,\big(c_{d-1}2^{b_{d-1}}\big)\prod_{t=1}^{d-1}\big(c_t2^{a_t}\big)\le 2^d\,S_d\prod_{t=1}^{d-1}S_t. \qquad\square$$

The bound is tight up to the factor $2^d$: for the Kronecker (Yates) circuit of the Walsh–Hadamard matrix there is one group, and the ratio is exactly $2^{-d}$ (checked by `verify.py`).

## 4. Proposition D (every fixed depth)

**Proposition D.** Every layered depth-$d$ linear circuit ($d\ge2$) for $F_G$ satisfies
$$N^{e(1/d)}\ \le\ 2\,B^{2(d-1)}\Big(\prod_{s=1}^d S_s\Big)^{1/d}\ \le\ \frac{2}{d}\,(1+\log S)^{2(d-1)}\,S,\qquad e(1/d)=\frac{1+\sqrt{1+(d-1)^2}}{d}.$$

*Proof.* Apply Theorem S+ with $\theta=1/d$ to $F_G=\sum_g M_g$ (G1). Dead groups contribute $0$ (G2). A live group contributes
$$\operatorname{supp}(M_g)^{1/d}\operatorname{rank}(M_g)^{(d-1)/d}=\big(\operatorname{supp}(M_g)\operatorname{rank}(M_g)^{d-1}\big)^{1/d}\le 2\Big(\prod_s S_s\Big)^{1/d}$$
by (G3), and there are at most $B^{2(d-1)}$ live groups. The second inequality is $B\le1+\log S$ and the AM–GM inequality $(\prod_sS_s)^{1/d}\le S/d$. $\square$

| $d$ | 2 | 3 | 4 | 5 | 6 | 8 |
| :-- | :-- | :-- | :-- | :-- | :-- | :-- |
| $e(1/d)-1$ | 0.2071 | 0.0787 | 0.0406 | 0.0246 | 0.0165 | 0.0089 |

In general $e(1/d)=1+\frac1{2d(d-1)}-O(d^{-4})$.

### Removing the logarithmic factor

The tensor-power improvement in this section and its Lean formalization were contributed by [meteosimaji](https://github.com/meteosimaji) in [PR #1](https://github.com/ObuchiYuki/fourier-bounded-depth/pull/1).

**Corollary.** Every layered circuit in Proposition D satisfies
$$N^{e(1/d)}\le\Big(\prod_{s=1}^d S_s\Big)^{1/d}\le S/d.$$

*Proof.* In $G^p$, the group order is $N^p$ and the exponent is unchanged. Thus the same field is admissible. Characters of $G^p$ are products of characters of the factors, so its character table is $F_G^{\otimes p}$ after reindexing. The factorization with layers $L_s^{\otimes p}$ has the same depth, with $S_s^p$ wires at layer $s$. Its total is at most $S^p$. If $B=1+\lfloor\log S\rfloor$, then $S<2^B$, so the number of degree classes per degree for the powered circuit is at most $pB$. Proposition D now gives
$$N^{p e(1/d)}\le 2(pB)^{2(d-1)}\Big(\prod_{s=1}^d S_s\Big)^{p/d}.$$
The $p$-th root of the prefactor tends to $1$ for fixed $d$ and $S$. Iterated squaring, as used in Lean, gives the same conclusion along $p=2^n$. The total-wire bound follows by AM–GM. $\square$

**Size–depth corollary.** Let $N>1$ and $d\ge2$. Rationalizing the exponent gives
$$e(1/d)-1=\frac{1}{d\big(d-1+\sqrt{1+(d-1)^2}\big)}\ge\frac{1}{d(2d-1)}.$$
Taking logarithms in $S\ge dN^{e(1/d)}$ gives the exact inequality
$$\log N\le d\big(d-1+\sqrt{1+(d-1)^2}\big)\log(S/(dN)).$$
Since $S/(dN)\ge1$, this implies $\log N\le d(2d-1)\log(S/(dN))$. In particular,
$S\le N(\log N)^C$ for a fixed $C>0$ forces $d=\Omega\big(\sqrt{\log N/\log\log N}\big)$.
For $C>1/2$, this first gives $\log d\ge(1/2-o(1))\log\log N$. Substituting into
$\log(S/(dN))\le C\log\log N-\log d$ gives
$$d\ge (1-o(1))\sqrt{\frac{\log N}{(2C-1)\log\log N}}.$$

An all-depth bound follows by writing $x=\ln N/d^2>0$ and using $e(1/d)-1\ge1/(2d^2)$.
Then $(S/N)^2\ge d^2\exp(x)\ge\exp(1)\ln N$, since $\exp(x-1)\ge x$.
Thus $S\ge N\sqrt{\exp(1)\ln N}$ for every layered depth $d\ge2$.

**Circuits whose wires skip layers (paper only).** Subdividing every wire that skips layers by relay nodes gives a layered circuit of the same depth with at most $2dS$ wires (the factor $2$ covers outputs that are also intermediate nodes). Applying the log-free layered bound gives $S\ge\tfrac12 N^{e(1/d)}$.
For $S\le N(\log N)^C$ with fixed $C>0$, this still forces
$d=\Omega\big(\sqrt{\log N/\log\log N}\big)$.

## 5. Remarks

* **What is used about $F_G$.** Only (P4). Lemma G holds for every matrix and every field. Proposition D is nontrivial exactly for matrices whose rectangle value at $\theta=1/d$ is $N^{1+\Omega(1)}$; for permutation matrices or low-rank matrices the same argument gives only trivial bounds.
* **Ceiling of the method.** A linear program over the exponents of $c_t,a_t,b_t$ shows that S+ together with the degree-class constraints cannot give an exponent above $e(1/d)$ (computation in the research notes; not part of this repository).
* **Threshold circuits.** By Alman and Li (FOCS 2025, Theorem 1.6), an $N^{1+\Omega(1)}$ lower bound for depth-2 linear circuits for the Walsh–Hadamard matrix implies a $2^{\Omega(n)}$ lower bound on the number of exact-threshold gates in a $\mathrm{SUM}\circ\mathrm{ETHR}$ circuit for inner product mod 2. Corollary S1 supplies the hypothesis (with $G=(\mathbb Z/2)^n$ over $\mathbb Q$). This consequence is not formalized here.
