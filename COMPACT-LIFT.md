# Part I: from the coarse functor to the IndCoh lift

This ledger separates the checked ordinary-category step from the
geometric and enriched inputs in
[GLC I v3, §§1.4.5 and 1.6](https://arxiv.org/html/2405.03599v3#S1.SS6).

| Input or inference | Status here |
| --- | --- |
| Restrict the already continuous coarse functor to the compact automorphic objects. Its image is eventually coconnective, with a bound allowed to depend on the object (Theorem 1.6.2). | The restriction and bound are supplied as a functor and an object predicate; the estimate in §2 is open. |
| The coarsening functor is t-exact and gives an equivalence between the eventually coconnective parts (§1.6.3). | Supply the equivalence and a natural comparison square, not just unrelated objectwise isomorphisms. No global equivalence is assumed. |
| Factor the restriction through bounded QCoh, apply the inverse bounded equivalence, and include in IndCoh. | Lean checks the ordinary functor, the natural isomorphism after coarsening, and an isomorphism between any two bounded lifts equipped with comparisons. |
| Extend from the compact subcategory and compare after coarsening (Corollary 1.6.5). | [The ordinary assembly](GLC1CompactExtension.lean) is checked given existence of a continuous extension of the chosen compact lift, continuity after coarsening, and full faithfulness of restriction on continuous functors to the coarse target. The enriched universal property and its application remain open. |
| Upgrade the lift to a QCoh-module functor (§1.7). | Separate and open. |

The extension lemma applies a chosen comparison on compact objects.
Lean checks its restriction equation and uniqueness for the fixed
extension. It does not prove existence or uniqueness of an enriched
continuous lift. To supply these inputs, identify the automorphic
category as the stable Ind-completion of its compact subcategory,
show the compact lift is exact, and use the stable Ind universal
property in both targets. Exactness is needed to pass from the
filtered-colimit extension to a continuous functor; full faithfulness
in the lifted target supplies uniqueness of the lift with its
compact restriction.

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
