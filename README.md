# Second place for connected Sombor sums on triangle-free graphs

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Literature and priority](Literature.md) · [Citation](CITATION.cff)

[Volodymyr Osmuk](https://orcid.org/0009-0000-4026-2249) directed the project. OpenAI ChatGPT and Codex generated the mathematics, formal proofs, checks and paper. Anthropic’s Claude [reviewed](Verification.md#standard-sandbox-review) revision [`63ca5012`](https://github.com/volodimier/triangle-free-sombor-runner-up/tree/63ca501278817166f57375f992f5c87b4a55f0ea) and suggested the fixed-size limit in Section 8.

The balanced complete bipartite graph wins for every group size. The graph in second place can change. On five vertices, a star is second for pairs and triples, a pentagon for groups of four, and the balanced graph with one edge erased for groups of five.

[Lean statements and proofs](Solution.lean) · [Independent specification](Challenge.lean) · [Verification record](Verification.md) · [Machine-readable metadata](formalization.yaml)

## Classification

Let $G$ be any simple triangle-free graph on $n\ge4$ vertices, including a disconnected graph. Take $2\le k\le n$. For each unordered $k$-element subset $S$ that induces a connected graph, use the degrees in the full graph to compute

$$
F_k(G)=\sum_{\substack{S\subseteq V(G),\ |S|=k\\ G[S]\ \mathrm{connected}}}
\sqrt{\sum_{v\in S}d_G(v)^2}.
$$

Write $a=\lfloor n/2\rfloor$ and $b=\lceil n/2\rceil$. First place goes to $T=K_{a,b}$. Exclude all copies of $T$.

- **Move** a vertex from the smaller part to the larger one, choosing either part when equal. Put in all cross edges to obtain $A=K_{a-1,b+1}$.
- **Delete** any one edge of $T$ to obtain $E=T-e$.

| Order | Move is second | Deletion is second |
| --- | --- | --- |
| Even, at least 4 | Every allowed size | Never |
| Odd, 5 to 9 | 2 to 4, except (5,4) | 5 and above |
| Odd, 11 to 19 | 2 to 5 | 6 and above |
| Odd, 21 to 51 | 2 to 6 | 7 and above |
| Odd, at least 53 | 2 to 7 | 8 and above |

**Pentagon exception.** At $(n,k)=(5,4)$ the cycle $C_5$ takes second place. Each of its five four-vertex subsets induces a path and earns 4, giving 20. The star earns $4\sqrt{19}$.

Every entry specifies a unique isomorphism class. The starting order 53 in the last row is sharp. At 51 vertices, deletion still beats the move for groups of seven.

## What Lean proves

The public statements in [Solution.lean](Solution.lean) use the raw score. The predicate `Six.IsSecond H k` requires $H$ to be triangle-free, excludes copies of $T$, compares against **every** eligible nonwinner, and characterizes equality by graph isomorphism.

| Declaration in namespace Six | Meaning |
| --- | --- |
| `first_place` | First place and its full equality condition |
| `witnesses` | Both candidates exist at every admissible order and are eligible |
| `move_runner_up` | The move column, with uniqueness |
| `deletion_runner_up` | The deletion column, with uniqueness |
| `pentagon` | The five-cycle exception, with uniqueness |
| `cutoff_eight` | Both strict comparisons for odd orders from 53 |
| `boundary_51` | The strict opposite comparison at 51 for groups of seven |

[Alignment.lean](checks/Alignment.lean) checks the direct score definition and derives the entire table with its ranges written explicitly. It also checks the sizes of both parts. All vertex labels lie in `Fin n`.

## Proof

Sections 3–4 of the paper use [Erdős’s degree comparison and the incidence estimate from our earlier work](Literature.md#sources-for-the-graph-reduction) to turn missing edges into score gaps.

**Reduce the graph problem.** A bipartite nonwinner on a balanced split lies in a copy of $E$. A graph on the next split lies in a copy of $A$. Proper subgraphs of either candidate score strictly less. More uneven splits lose at least four edges at even orders and six at odd orders. For the [Erdős–Gallai bound](Literature.md#sources-for-the-graph-reduction) on a nonbipartite triangle-free graph, take a vertex of maximum degree $d$. Its neighbourhood is independent and there is an edge outside that neighbourhood. Each neighbour can meet at most one endpoint of this edge. Counting the remaining vertices using the maximum degree gives $e(G)\le(n-1-d)d+1$. The [reduction](Six/Reduce.lean) converts the edge and degree bounds to score losses. The proofs at orders [four and five](Six/ReduceFive.lean) and [seven](Six/StructureSeven.lean) handle the small exceptions.

**Explain the switch.** Normalize the score by $\sqrt{k}\binom nk$. Let $U$ be the average root mean square of the degrees over all groups of size $k$. Let $L$ be the contribution of the disconnected groups to that same average, with the same denominator. The normalized score is $f=U-L$. At odd orders compare

$$
nk(f(E)-f(A))=B-J,\qquad
B=nk(U_E-U_A),\quad J=nk(L_E-L_A).
$$

For odd $n\ge121$, [the moment bounds](Six/Mom.lean) give $1.91<B<2.34$. The [disconnected-set counts](Six/Loss.lean) and [binomial estimates](Six/Bin.lean) give $J>2.43$ through seven and $J<1.895$ from eight. The sign is therefore strict in both directions. The proof uses the common center $n/2$ and the exact first and second moments of sampling without replacement. [Large.lean](Six/Large.lean) also proves the even case from 120.

**Why eight?** For fixed $k\ge3$ as odd $n$ tends to infinity, Section 8 gives $nk(f(E)-f(A))\to 2-k(2k-1)/2^{k-2}$. The limit is $-27/32$ at seven and $1/8$ at eight. This explains the switch. The uniform estimates and finite checks establish exactly when it occurs. The limit itself lies outside the seven Lean statements.

**Check all smaller orders.** For $4\le n<120$ the Lean kernel verifies all 7,018 admissible pairs $(n,k)$. [Integer bounds](Six/Envelope.lean) based on the same moments usually suffice. [Direct sums](Six/FiniteForms.lean) handle the close cases. Integer square root estimates are certified by squaring, so the proof has no convergence or floating-point assumption. The [finite table](Six/TableCheck.lean) uses kernel reduction. [All.lean](Six/All.lean) joins the two ranges. The classification does not depend on running Python.

## Reproduce

With Lean 4.37.0, Git and Python 3.10 or later, start in the project directory.

```sh
lake exe cache get
python3 verify.py
```

The script checks module headers throughout the source tree, including the standalone programs in [checks/](checks/). It then builds the project, audits the proofs, runs the finite tests and replays the declarations. See the [module check](Verification.md#module-check) for the scope of the Palomar preparation test.

On a supported Linux host with bubblewrap, run Comparator in a fresh checkout.

```sh
lake comparator --config comparator.json --paranoid
```

The seven expected specification warnings belong to [Challenge.lean](Challenge.lean) alone. The solution imports no part of it. See [Verification.md](Verification.md) for the latest local run and the earlier review with Comparator’s standard sandbox.

### Build the paper

The [paper](paper/main.pdf) follows the proof at [`b066ea4d`](https://github.com/volodimier/triangle-free-sombor-runner-up/tree/b066ea4d0ab4b14fd3a32995aaa9a07372100d59). Sections 3–5 reduce the graph problem, Sections 6–8 prove the estimates for large orders, and Sections 9–10 cover the finite computation and the mapping to Lean. The illustration uses TikZ. With a TeX Live installation including Latin Modern, AMS, TikZ, booktabs, fancyhdr, microtype and hyperref, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The [checksums](SHA256SUMS) cover the distributed files. Locally rebuilt PDFs can differ in metadata.

## Credits and related work

The [search record](Literature.md) documents earlier results for pairs, triples and the full set. We found no previous all-size classification with this cutoff. Priority remains unconfirmed. The adversarial checks were AI-generated and no human peer review is claimed.

- The [Connected modules](Connected/) come from [Connected Sombor Turán](https://github.com/volodimier/connected-sombor-turan/tree/3c13c15bcb92b94d63bbbdac1577a802289aae2d/Connected), [Palomar version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000112&version=1), under the [MIT license](LICENSE).
- The earlier [triplet runner-up project](https://github.com/volodimier/triplet-sombor-runner-up/tree/0689d3a7146ff948722d3d85725de0af35b86053) treats groups of three with general forbidden clique sizes.
- Wang, Gao, Zhao and Liu, [Sharp upper bound on the Sombor index of bipartite graphs with a given diameter](https://doi.org/10.1007/s12190-023-01955-8), *Journal of Applied Mathematics and Computing* 70 (2024), 27–46. Theorem 3(iii), pp. 42–44, gives $F_2(A)$ and $F_2(E)$ as the second and third largest values for connected bipartite graphs of order $n\ge4$. Our pair case gives the same runner-up $A$ among all triangle-free graphs. For odd $n\ge53$, their third-place graph $E$ becomes the runner-up at $k=8$.
- Li and Zhang, [Sharp upper bounds for Zagreb indices of bipartite graphs with a given diameter](https://doi.org/10.1016/j.aml.2010.08.032), *Applied Mathematics Letters* 24 (2011), 131–137. Theorem 3.3 gives the same bipartite runners-up at $k=n$, where a connected graph scores the square root of its first Zagreb index.
