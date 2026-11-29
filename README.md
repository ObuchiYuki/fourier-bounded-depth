# Bounded-Depth Linear Circuits for Finite Fourier Transforms

**Every fixed depth $d$ needs $N^{1+1/(2d(d-1))-O(d^{-4})}$ wires; depth 2 needs $2N^{1.207}$.**

[![verify](https://github.com/ObuchiYuki/fourier-bounded-depth/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/fourier-bounded-depth/actions/workflows/verify.yml)
[![lean](https://github.com/ObuchiYuki/fourier-bounded-depth/actions/workflows/lean.yml/badge.svg)](https://github.com/ObuchiYuki/fourier-bounded-depth/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24646305.svg)](https://doi.org/10.5281/zenodo.24646305)

**Author:** Yuki Obuchi  
**First published:** 2026-11-29  
**DOI:** [10.5281/zenodo.24646305](https://doi.org/10.5281/zenodo.24646305) (all versions; per-version DOIs are listed on Zenodo)  
**Status:** research note (not peer-reviewed). The Lean development uses OpenAI's Lean library ([lean/](lean/)).

Let $G$ be a finite abelian group of order $N$ and $K$ a field in which $N$ is invertible and which contains a primitive root of unity of order $\exp(G)$. The character table $F_G$ is the matrix of the Fourier transform of $G$ over $K$ (for $G=(\mathbb Z/2)^n$ it is the Walsh–Hadamard matrix). A **layered linear circuit of depth $d$** for $F_G$ is a factorization $F_G=L_d\cdots L_1$; its **wires** are the nonzero entries of the factors, $S_s$ in layer $s$ and $S=\sum_sS_s$ in total. Coefficients are arbitrary and fan-in is unbounded.

$$
\boxed{\ N^{\,e(1/d)}\ \le\ \Big(\prod_{s=1}^d S_s\Big)^{1/d}\ \le\ \frac{S}{d},\qquad
e(1/d)=\frac{1+\sqrt{1+(d-1)^2}}{d}\ }
$$

For depth 2 this gives

$$
\boxed{\ S\ \ge\ 2\,N^{(1+\sqrt2)/2}=2\,N^{1.2071\ldots}\ }
$$

| $d$ | 2 | 3 | 4 | 5 | 6 | 8 |
| :-- | :-- | :-- | :-- | :-- | :-- | :-- |
| $e(1/d)-1$ | 0.2071 | 0.0787 | 0.0406 | 0.0246 | 0.0165 | 0.0089 |

In general $e(1/d)=1+\frac{1}{2d(d-1)}-O(d^{-4})$. Consequently, circuits with $N(\log N)^{O(1)}$ wires need depth $\Omega\Big(\sqrt{\log N/\log\log N}\Big)$.

## Where this comes from

The bounds are consequences of a theorem of OpenAI (*The logarithmic exponent of finite Fourier transforms*, 2026-11-24, Theorem 2.2): a certain spectral "price" of the four-legged tensor of $F_G$, placed at the corners of an $L\times W$ rectangle, equals $(L+\sqrt{L^2+W^2})\log N$. OpenAI uses it for the $N\sqrt{\log N}$ lower bound on unbounded-depth circuits with fan-in 2. This note applies the same price to sums of matrices instead.

1. **Support–rank inequality (S+).** Collapsing the rectangle to its two sides reads off support and rank. The value of the price is subadditive under matrix sums. Hence, for any decomposition $F_G=\sum_g M_g$,
   $$\sum_g\operatorname{supp}(M_g)^{\theta}\operatorname{rank}(M_g)^{1-\theta}\ \ge\ N^{\theta+\sqrt{1-2\theta+2\theta^2}}\qquad(0<\theta<1).$$
2. **Depth 2.** $UV$ is the sum of the rank-one products of the columns of $U$ and the rows of $V$. Apply S+ at $\theta=1/2$ and then AM–GM.
3. **Depth $d$.** Group the paths of the circuit by the dyadic in- and out-degree classes of the nodes they pass through. A purely combinatorial count (Lemma G) gives $\operatorname{supp}(M_g)\operatorname{rank}(M_g)^{d-1}\le 2^d\prod_sS_s$ for every group. Apply S+ at $\theta=1/d$. There are at most $(1+\log S)^{2(d-1)}$ groups.
4. **Tensor powers.** Apply the depth-$d$ bound to the layerwise Kronecker powers for $G^p$. The layer supports become $S_s^p$, and the overhead is polynomial in $p$. Taking $p$-th roots removes it.

## Results

| Statement | Where |
| :--- | :--- |
| S+: $\sum_g\operatorname{supp}(M_g)^\theta\operatorname{rank}(M_g)^{1-\theta}\ge N^{e(\theta)}$ for every decomposition of $F_G$ | Lean `splus` |
| Depth 2: $\operatorname{supp}U+\operatorname{supp}V\ge 2N^{(1+\sqrt2)/2}$ whenever $UV=F_G$ | Lean `depth2_lower` |
| Lemma G: grouping identity, dead groups vanish, $\operatorname{supp}\cdot\operatorname{rank}^{d-1}\le2^d\prod S_s$ (any matrix, any field) | Lean `sum_lowG`, `dead_matrix`, `lemmaG` |
| Proposition D, before taking tensor powers | Lean `depthD_lower`, `depthD_lower_wires` |
| Log-free product and total-wire bounds | Lean `depthD_lower_log_free`, `depthD_lower_wires_log_free` |
| Logarithmic size–depth inequality | Lean `depthD_log_tradeoff` |
| Wires that skip layers (replace $S$ by $2dS$); asymptotic depth consequence | PROOF.md only |

## Proof and verification

- [PROOF.md](PROOF.md): the complete argument, with the exact statements used from OpenAI's paper.
- [verify.py](verify.py): a standalone checker that uses only the Python standard library (Python 3.10+). It cannot check OpenAI's spectral theorem. It checks everything else independently of the Lean code: the exponent algebra; Lemma G on random layered circuits over $\mathrm{GF}(p)$ of depths 2–6 (grouping identity, dead groups vanish, the inequality, the number of groups); tightness of Lemma G up to $2^d$ on Kronecker circuits; and consistency with the known upper bounds.

```sh
python3 verify.py          # well under a second
python3 verify.py --deep   # more and larger random circuits
```

## Lean formalization

[lean/](lean/) contains the formalization (about 1,000 lines). There is no `sorry`, `native_decide` or added axiom in the development. The v1.0.0 axiom report lists only `propext`, `Classical.choice` and `Quot.sound` ([lean/axioms-full.txt](lean/axioms-full.txt)).

| Lean theorem | Statement |
| :--- | :--- |
| `DLin.splus` | S+, for every admissible pair $(G,K)$ and every finite decomposition |
| `DLin.depth2_lower` | `2 * N ^ ((1 + √2) / 2) ≤ supp U + supp V` whenever `U * V = fourierMatrix G K` |
| `DLin.LCirc.lemmaG` | Lemma G for every layered circuit over every field |
| `DLin.depthD_lower` | `N ^ ((1 + √(1 + (k+1)^2)) / (k+2)) ≤ 2 * B ^ (2(k+1)) * suppProd ^ (1/(k+2))` (depth $d=k+2$) |
| `DLin.depthD_lower_wires` | the same with `(2/(k+2)) * (1 + log₂ S) ^ (2(k+1)) * S` on the right |
| `DLin.depthD_lower_log_free` | `N ^ e(1/d) ≤ suppProd ^ (1/d)` |
| `DLin.depthD_lower_wires_log_free` | `d * N ^ e(1/d) ≤ S` |
| `DLin.depthD_log_tradeoff` | `log N ≤ d * (d - 1 + √(1 + (d - 1)^2)) * log (S / (d * N))` |

**Trust base.** The spectral input is not assumed. It is imported from OpenAI's Lean library (`github.com/openai/math`, commit `3344da5`): `matrix_spectral_plane` and `tangentPlane_fourierPlaneLaws` (the price exists over every field), `fourier_rectanglePrice` (Theorem 2.2), `exists_rectangle_point` and `phasePointValue_add_le` (subadditivity under sums), `fourierPhasePrice_width_zero` / `_height_zero` (support and rank on the collapsed sides). The axiom report therefore covers OpenAI's proofs as well. Our definitions to audit are in [lean/DLin/Circuit.lean](lean/DLin/Circuit.lean) (`LCirc`, `matrix`, `wires`) and [lean/DLin/Basic.lean](lean/DLin/Basic.lean) (`supp`). `fourierMatrix` and `Admissible` are OpenAI's.

**Building.** OpenAI's library is about 28 GB built, so CI does not rebuild it.
- **CI** ([lean.yml](.github/workflows/lean.yml)) builds the Mathlib-only part (Lemma G, the grouped decomposition, dead groups and the layerwise Kronecker square) at the Mathlib revision pinned by OpenAI. It prints those axioms, checks that no source file contains `sorry`, `admit`, `native_decide` or `axiom`, and checks the original release's committed axiom report.
- **The full build** ([lean/build-with-oai.sh](lean/build-with-oai.sh)) compiles our modules against a local build of OpenAI's library. The v1.0.0 build log is [lean/build-full.log](lean/build-full.log).

```sh
cd lean && lake exe cache get && lake build && lake env lean AxiomsCore.lean   # Mathlib-only part
OAI_LEAN=/path/to/openai/math/lean ./build-with-oai.sh                         # everything
```

## Scope

- The spectral theorem is OpenAI's. What this note adds is the application of the price to sums (S+) and the degree-class grouping (Lemma G). By the usual standards both are short steps. We call the results corollaries of OpenAI's theorem, not independent results.
- The only explicit matrices known to us for which the method gives a nontrivial bound are character tables and matrices built from a few of them by products. For permutation or low-rank matrices it gives only trivial bounds.
- The exponent $e(1/d)$ is the ceiling of this method (S+ plus degree classes), not a claim about the true complexity. The best known upper bounds are of the form $N^{1+c/d}$.
- The model is linear circuits with arbitrary coefficients. Nothing here applies to general Boolean circuits.

## Related work

Jukna's book (*Boolean Function Complexity*, 2012, Chapter 13) records that no explicit $n^{1+\Omega(1)}$ lower bound is known even for depth-2 linear circuits. The known explicit lower bounds for fixed depth are only slightly superlinear. Alman and Li (FOCS 2025) prove $N^{1+\Omega(1)}$ for the Walsh–Hadamard matrix in depth 2 under SETH or OVC. Their Theorem 1.6 shows that an unconditional bound of this form implies a $2^{\Omega(n)}$ lower bound for $\mathrm{SUM}\circ\mathrm{ETHR}$ circuits computing inner product mod 2. Corollary S1 supplies that hypothesis, given OpenAI's theorem. OpenAI's paper does not discuss bounded-depth circuits.

To the best of our knowledge, the bounds above have not appeared before. Our search covered arXiv, OpenAlex, citations of Alman–Li 2025 and Alman–Guan–Padaki 2022, and OpenAI's 2026-11-24 releases, as of 2026-11-28. This is a research note, not a peer-reviewed publication.

## References

1. OpenAI. *The logarithmic exponent of finite Fourier transforms.* OpenAI Math Release preprint, 2026-11-24. https://github.com/openai/math (Section 2: Theorem 2.1, equations (2.2), (2.3), Theorem 2.2).
2. OpenAI. *Euclidean geometry in the asymptotic spectrum of tensors.* OpenAI Math Release preprint, 2026-11-24. https://github.com/openai/math (Theorem 1.1).
3. Josh Alman and Baitian Li. *Kronecker powers, orthogonal vectors, and the asymptotic spectrum.* FOCS 2025. [arXiv:2509.14489](https://arxiv.org/abs/2509.14489).
4. Josh Alman, Yunfeng Guan and Ashwin Padaki. *Smaller low-depth circuits for Kronecker powers.* [arXiv:2211.05217](https://arxiv.org/abs/2211.05217).
5. Stasys Jukna. *Boolean Function Complexity: Advances and Frontiers.* Springer, 2012. Chapter 13.

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *Bounded-Depth Linear Circuits for Finite Fourier Transforms: Every Fixed Depth Needs N^{1+Ω(1/d²)} Wires.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24646305

## Acknowledgments

[meteosimaji](https://github.com/meteosimaji) contributed the layerwise Kronecker-power argument that removes the logarithmic factor in Proposition D, the resulting stronger size–depth trade-off and all-depth layered wire bound, and the Lean formalization in [PR #1](https://github.com/ObuchiYuki/fourier-bounded-depth/pull/1). We gratefully acknowledge this mathematical contribution.

The argument was found, and its proofs, verifier and Lean formalization were drafted and checked, with the help of AI assistants (Claude by Anthropic; Gemini by Google for an independent cross-check of the mathematics). The author reviewed the final statements. The spectral theorem and its Lean formalization are OpenAI's.

## License

- Code ([verify.py](verify.py), [lean/](lean/) and the CI configuration): [MIT License](LICENSE).
- Text, proofs and the PDF note ([README.md](README.md), [PROOF.md](PROOF.md), `paper/`): [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-docs).

**Keywords:** linear circuits, bounded depth, Fourier transform, Walsh–Hadamard, character table, matrix rigidity, asymptotic spectrum, Lean 4.
