# Part I: from the coarse functor to the IndCoh lift

This ledger separates the checked ordinary-category step from the
geometric and enriched inputs in
[GLC I v3, §§1.4.5 and 1.6](https://arxiv.org/html/2405.03599v3#S1.SS6).

| Input or inference | Status here |
| --- | --- |
| Restrict the already continuous coarse functor to the compact automorphic objects. Its image is eventually coconnective, with a bound allowed to depend on the object (Theorem 1.6.2). | The restriction and bound are supplied as a functor and an object predicate; the estimate in §2 is open. |
| The coarsening functor is t-exact and gives an equivalence between the eventually coconnective parts (§1.6.3). | Supply the equivalence and a natural comparison square, not just unrelated objectwise isomorphisms. No global equivalence is assumed. |
| Factor the restriction through bounded QCoh, apply the inverse bounded equivalence, and include in IndCoh. | Lean checks the ordinary functor, the natural isomorphism after coarsening, and an isomorphism between any two bounded lifts equipped with comparisons. |
| Extend from the compact subcategory and compare after coarsening (Corollary 1.6.5). | Open. Use compact generation and the enriched Ind universal property; justify continuity of the extended lift and coarsening. Restriction must recover the natural comparison between continuous functors, not just comparisons on objects. |
| Upgrade the lift to a QCoh-module functor (§1.7). | Separate and open. |

The compact-stage functor must land in the eventually coconnective
subcategory; the extension need not. For example, let `E_N` be the finite direct sum of copies of a field
`k` in cohomological degrees −1 through −N. Each `E_N` is bounded below,
but the filtered colimit along the summand inclusions has nonzero
cohomology in every negative degree. This is a prose check, not a
formalized derived-category example. Filtered-colimit extension alone
also does not establish preservation of all colimits.

The identity-coarsening test in the Lean module uses the comparison
construction itself. It is an ordinary sanity check, not an
instantiation of the torus case. In [GLC I §1.5.4](https://arxiv.org/html/2405.03599v3#S1.SS5),
the genuine torus check uses that the nilpotent locus is the zero section.
