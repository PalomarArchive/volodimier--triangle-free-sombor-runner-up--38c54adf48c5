# Literature and priority record

The search for [Theorem 1](paper/main.pdf) and the [seven formal statements](Solution.lean) took place on 20 December 2026. We checked the full text of Wang et al. on 21 December 2026. OpenAI ChatGPT and Codex conducted the search under Volodymyr Osmuk’s direction.

**Finding.** We found no earlier source giving the complete second-place table for every connected set size on triangle-free graphs, the switch at eight with sharp starting order 53, or a matching formalization. Priority remains unconfirmed. Wang et al. already give the same runner-up value for $k=2$ on connected bipartite graphs. The endpoint at the full vertex set follows from a published bipartite theorem and a short bound. We make no claim to be first.

## What counts as a match

The graph has $n\ge4$ vertices, is simple and triangle-free, and may be disconnected. Each unordered set of $k$ vertices contributes once if it induces a connected graph. Its weight is the Euclidean norm of its degrees **in the original graph**. We exclude every copy of the balanced complete bipartite graph $T=K_{a,b}$, with $a=\lfloor n/2\rfloor$, $b=\lceil n/2\rceil$. We ask for the maximum among the remaining graphs and all equality cases. Write $A=K_{a-1,b+1}$ and $E=T-e$.

We checked results that could imply an individual row, even when they used different terminology. A paper about diameter three can identify $E$. A theorem on degree squares can settle the case $k=n$. A path sum can agree on triangle-free triples.

## Closest results

| Scope | Evidence and extent of overlap |
| --- | --- |
| Pairs, $k=2$ | Wang et al., Theorem 3(iii), give $F_2(A)$ in second place and $F_2(E)$ in third for connected bipartite graphs with $n\ge4$. Our runner-up agrees on this class and remains unique up to isomorphism among all triangle-free graphs. |
| Triples, $k=3$ | Our earlier [triplet result](https://github.com/volodimier/triplet-sombor-runner-up/blob/0689d3a7146ff948722d3d85725de0af35b86053/RunnerUp/Bipartite.lean) gives $A$ for every $n\ge4$. The new proof does not import it. |
| Full set, $k=n$ | Li and Zhang, Theorem 3.3, give precisely $A$ for even orders and $E$ for odd orders for the first Zagreb index on bipartite graphs. We read the original theorem and proof. The extension to the triangle-free setting is elementary, as shown below. |
| All sizes, first place | Our [connected Sombor project](https://github.com/volodimier/connected-sombor-turan/tree/3c13c15bcb92b94d63bbbdac1577a802289aae2d) gives the maximum, a score gap and stability. This repository reuses its [Connected modules](Connected/) under MIT. The [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000112&version=1) belongs to that earlier work. |
| Intermediate sizes | We found no earlier general second-place classification for $4\le k<n$ with these weights and connectivity rule. This includes the five-cycle exception, the smaller odd-order thresholds and the eventual cutoff. |

### Pairs and the two bipartite competitors

- I. Gutman, [Geometric approach to degree-based topological indices: Sombor indices](https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_11-16.pdf), *MATCH* 86 (2021), 11–16. Each connected pair is an edge.
- D. Gerbner, [On extremal values of some degree-based topological indices with a forbidden or a prescribed subgraph](https://doi.org/10.1016/j.dam.2024.10.008), *Discrete Applied Mathematics* 360 (2025), 459–466. [Preprint, Theorem 1.5 and proof](https://arxiv.org/pdf/2402.13403). The triangle-free maximum and stability argument for monotone degree indices provides a useful comparison with a complete bipartite graph.
- Z. Wang, F. Gao, D. Zhao and H. Liu, [Sharp upper bound on the Sombor index of bipartite graphs with a given diameter](https://doi.org/10.1007/s12190-023-01955-8), *Journal of Applied Mathematics and Computing* 70 (2024), 27–46. Published online 11 December 2023. Theorem 3(iii) is on p. 42, with the proof on pp. 42–44. Section 1 (p. 28) assumes simple connected graphs. Theorem 3 ranks the ordinary Sombor values across diameters.
- M. Bašić, I. M. Jovanović, M. Sepehr and N. Jafari Rad, [On extremal Sombor index of bipartite graphs with given order and diameter](https://doi.org/10.2298/FIL2604513B), *Filomat* 40 (2026), 1513–1539. See [Lemma 2.3 and Corollary 3.2, p. 1520](https://www.pmf.ni.ac.rs/filomat-content/2026/40-4/40-4-23-175.pdf#page=8). With complete adjacency between consecutive layers of sizes $1,b-1,a-1,1$, the two parity classes have sizes $a,b$ and only the edge between the outer vertices is absent. The diameter restriction matters.

#### Identifying the two graphs in Theorem 3(iii)

At $k=2$ a connected set is an edge, so $F_2$ equals the ordinary Sombor index. For every $n\ge4$, Wang et al. give the following values.

- **Second.** The part sizes are $\lfloor(n-2)/2\rfloor=a-1$ and $\lceil(n+2)/2\rceil=b+1$. This gives $F_2(A)$.
- **Third.** Their $G^{1,1}_{n,3}$ has consecutive layers of sizes $1,a-1,b-1,1$ (Lemma 4 on p. 30 and the construction before Theorem 1 on p. 36). Combining alternate layers gives parts of sizes $a,b$ up to order. Each consecutive pair of layers is completely joined. The two outer vertices form the only missing cross edge, giving $F_2(E)$.

Their theorem states the values. The proof uses strict comparisons between complete bipartite splits and the best value at diameter at least three. In our project, the Lean statement for second place explicitly characterizes equality by isomorphism. It allows disconnected competitors and nonbipartite triangle-free graphs. Our seven statements concern first and second place and the switch between the candidates. The third-place ranking above is attributed to Wang et al. Their theorem concerns pairs only and does not determine when $E$ overtakes $A$ at larger set sizes.

### Triples and other uses of “higher order”

- M. A. Sultan, F. Shaveisi and B. Edalatzadeh, [Triplet Sombor index of graphs](https://doi.org/10.46793/match.97-3.18026), *MATCH* 97 (2027), 1263–1280. [Definition 1](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n3/match97n3_1263-1280.pdf#page=3) uses unordered connected induced triples and ambient degrees.
- X. Ding, X. Zuo and A. Jahanbani, [On the triplet Sombor index: corrections and extremal results](https://doi.org/10.46793/match.98-1.46726), *MATCH* 98 (2027), 457–476. [Conjecture 2](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=19) asks for first place on connected triangle-free graphs. Both MATCH papers were available online by the search date. The years given here are the issue years.
- M. You and H. Deng, [On higher-order Sombor index](https://doi.org/10.22049/cco.2023.28658.1654), *Communications in Combinatorics and Optimization* 9 (2024), 579–594. [Equation (4), p. 580](https://comb-opt.azaruniv.ac.ir/article_14623_f60f8a2ae984bcb21f7626feb8c776a2.pdf#page=2) sums over paths of length $h$. This agrees for $h=1$ and for $h=2$ on triangle-free graphs. At $h=3$ the star $K_{1,3}$ has no spanning path, yet $F_4=\sqrt{12}$. The cycle $C_4$ has four undirected spanning paths and one connected four-set.
- B. Basavanagoud and G. Veerapur, [Chemical applicability of second order Sombor index](https://jims-a.org/index.php/jimsa/article/download/1122/359#page=3), *Journal of the Indonesian Mathematical Society* 29 (2023), 135–149, equation (1.7). This is another path convention.
- S. S. Shetty and K. A. Bhat, [Sombor index of hypergraphs](https://doi.org/10.46793/match.91-1.235S), *MATCH* 91 (2024), 235–254. [The degrees count incident hyperedges](https://match.pmf.kg.ac.rs/electronic_versions/Match91/n1/match91n1_235-254.pdf#page=2). Taking connected sets as hyperedges would generally change the degrees being measured.

### The full set and the first Zagreb index

S. Li and M. Zhang, [Sharp upper bounds for Zagreb indices of bipartite graphs with a given diameter](https://doi.org/10.1016/j.aml.2010.08.032), *Applied Mathematics Letters* 24 (2011), 131–137. See [the full text, Theorem 3.3](https://www.sciencedirect.com/science/article/pii/S0893965910003034) and [Borovićanin, Das, Furtula and Gutman, Bounds for Zagreb indices, Theorem 47](https://match.pmf.kg.ac.rs/electronic_versions/Match78/n1/match78n1_17-100.pdf#page=24), *MATCH* 78 (2017), 17–100.

At $k=n$ a connected graph scores $\sqrt{M_1(G)}$, where $M_1(G)=\sum_v d_v^2$. A disconnected graph scores zero. In a nonbipartite triangle-free graph the open neighbourhoods of the endpoints of every edge are disjoint independent sets and cannot cover the vertex set. Summing the degree sums over edges gives

$$
M_1(G)\le(n-1)e(G)\le(n-1)(ab-1)<nab-2(n-1)=M_1(E).
$$

The second inequality uses the equality case of Mantel’s theorem. The strict comparison uses $ab>n-1$ for $n\ge4$. This leaves the bipartite ranking. The one-edge deletion costs $2(n-1)$ in $M_1$, while the move costs $n$ at even orders and $2n$ at odd orders.

For $k=n-1$ the corresponding expression is a sum of $\sqrt{M_1(G)-d_v^2}$ over vertices $v$ for which $G-v$ is connected. We included vertex-deletion and degree-moment searches because the full-set reduction does not decide this case.

## Sources for the graph reduction

- **Degree comparison (Section 3).** P. Erdős, [Turán Pál gráf tételéről](https://www.renyi.hu/~p_erdos/1971-27.pdf), *Mat. Lapok* 21 (1970), 249–251, pp. 249–250. In the triangle-free case, the neighbourhood of a maximum-degree vertex and its complement give a complete bipartite graph whose degrees dominate the original degrees vertex by vertex.
- **Incidence counting and balancing (Sections 3–4).** Our earlier [Connected Sombor Turán paper](https://github.com/volodimier/connected-sombor-turan/blob/3c13c15bcb92b94d63bbbdac1577a802289aae2d/paper/main.pdf) uses that comparison on p. 2. Here inequality (2) specializes its inequality (3) on p. 3 to two parts with $L=(n/2)^2$. We follow the same steps of increasing degrees and then balancing the parts. The pair estimate also uses the sum of degree cubes as on p. 4.
- **Nonbipartite edge bound (Section 5).** P. Erdős, [On a theorem of Rademacher–Turán](https://old.renyi.hu/~p_erdos/1962-09.pdf), *Illinois J. Math.* 6 (1962), 122–127, Lemma 1, p. 123. Erdős credits the bound to himself and Gallai and records an independent discovery by Andrásfai. We give a direct proof of $e(G)\le\lfloor(n-1)^2/4\rfloor+1$ for nonbipartite triangle-free graphs.

## Other formalizations checked

- [meanpickle, Extremal.lean](https://github.com/meanpickle/triplet-sombor-conjecture-lean4/blob/b4ccdae491f592eee88c551c61a3f75f8bfd8fe9/lean_tso/TripletSombor/Extremal.lean) and [ZachL111, triplet Sombor](https://github.com/ZachL111/open-conjectures-public/tree/f7b342f99d6c98199e4edc6b79593b3ac55345f7/problems/graph-hunt-2/triplet-sombor) address the triplet maximum.
- [richcfno1, triangle-free triplet Sombor](https://github.com/richcfno1/formal-math-studies/tree/dd36ab00590087af3529d3e3edefa607fa367944/studies/triangle-free-triplet-sombor) includes a refinement for nonbipartite graphs. The separately titled [second triplet value](https://github.com/richcfno1/formal-math-studies/tree/dd36ab00590087af3529d3e3edefa607fa367944/studies/triplet-sombor-spiders) concerns the lower end of the ranking.
- Our earlier [triplet runner-up theorem](https://github.com/volodimier/triplet-sombor-runner-up/tree/0689d3a7146ff948722d3d85725de0af35b86053) is the closest formal precedent for second place. It varies the forbidden clique size and fixes $k=3$. The present result fixes the forbidden clique at three and varies the set size.

## Search method and limitations

We searched scholarly and general web results, publisher sites and PDFs, arXiv full text, GitHub code and repository names, web-indexed Zenodo and Palomar pages, and the public GitHub repositories indexed under PalomarArchive. We followed references and compared definitions and graph families. Representative queries included

- “connected Sombor”, “triplet Sombor”, “higher-order Sombor”, “second order Sombor”, “k-tuple Sombor”, “Steiner Sombor” and “connected induced subsets”
- “second largest”, “second maximum”, “runner-up”, “sharp gap”, “stability”, “balanced minus one edge”, “diameter three”, “triangle-free”, “bipartite” and “Turán”
- “sum of squares of degrees”, “first Zagreb index”, “degree moments”, “vertex deletion”, “second extremal”, and Chinese terms for bipartite graphs, diameter and second-largest Sombor index
- author names, titles, DOIs, theorem numbers, Lean identifiers and variants of “Sombor” with “formalization”, “triangle-free” or “runner-up”.

The live Palomar search endpoint was inaccessible. Indexed repositories and web results give partial coverage. Unindexed work, other terminology, very recent results and private formalizations may be missing. Repeat the search before making any claim about priority.
