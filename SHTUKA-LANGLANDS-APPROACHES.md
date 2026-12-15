# Research backlog: routes from arithmetic shtukas to Langlands

Ideas to try later, not additions to the checked proof. See
[the definitions and source concordance](SHTUKAS-OVER-SPEC-Z.md) and
[the existing proof dependencies](DEPENDENCIES.md). Keep three targets
separate: recovering the numerical construction in the Alpöge release,
simplifying de Rham geometric Langlands, and building toward an arithmetic
Langlands correspondence. Evidence for one is not evidence for all three.

## Experiments

| Priority | Route | First deliverable | What would stop or redirect it |
|---|---|---|---|
| 1 | **Recover Frobenius descent from matrix ranks.** Isolate the probes that make the numerical test complete in the classical model. | Port Proposition 5.4: use a matrix with kernel the given subspace to recover Frobenius stability, then descend a basis. Check both a split example and the non-invariant line in 𝔽₄². Ask whether a smaller probe family suffices. | If a proposed probe family cannot distinguish lines or detect the relevant kernels, do not promote it to a descent criterion. The test over 𝔽ₚ alone is vacuous. |
| 2 | **Add moving legs on the function-field side.** Try to carry the numerical invariants through modifications, not just Frobenius descent at a fixed point. | For Gₘ, compare a single-leg degree-one modification against its Picard-stack translation and check composition of two legs. Keep the modification point and its maps in the interface. | A comparison that forgets the leg, identifies nonisomorphic rank-one local systems, or cannot distinguish the identity from a nontrivial modification cannot recover the Hecke action. |
| 3 | **Reconstruct via enriched probes.** Try to replace real ranks by a small family of mapping complexes or a tensor fibre functor with enough probes. | Compare what ordinary ranks and what mapping complexes can see on a split object versus a non-split self-extension. Propose the smallest stable test category that detects the difference, and separate object detection from full faithfulness. | If the probe is conservative but cannot recover morphisms, limit the claim to detection. If enrichment rebuilds the full original theory, count that cost rather than calling it a simplification. |
| 4 | **Categorify the local-to-global numerical package.** Start with §16.4 of the Ulam paper, not with a presumed sheaf of categories over Spec ℤ. | In the classical lattice model, derive the reduction-image defect from the relevant torsion piece. Specify which further data would yield real scaling and turn the product inequality into a degree bound. | If all the hard work is put into a new degree or gluing axiom, treat the result as a reformulation. Do not infer the Gaussian layer from categorical rank alone. |
| 5 | **Build a characteristic-zero comparison.** Try a realization on the split torus that is independent of any unproved general mixed-characteristic comparison. | State the precise source and target categories and functor variances. Compare the unit, one Hecke operator and its composition with another in the existing torus model. Specify how to distinguish local systems with the same fibre rank. | If compatibility needs a realization that has not been constructed, isolate and price that construction. Do not transfer a positive-characteristic result to de Rham GLC by analogy. |
| 6 | **Try a small replacement in the published proof.** Work backward from the monad unit in GLC V §1. | Pick one input, preferably an irreducible-locus detection or unit comparison statement. State the old hypothesis and the proposed substitute side by side; prove that the latter suffices without importing the old argument in disguise. | If the substitute needs the same geometric estimates or imports their equivalents, record no dependency saving. If only the rank-one case works, record exactly that scope. |
| Later | **Arithmetic Langlands stress test.** Look for one arithmetic prediction before proposing a general correspondence. | In rank one over a specified global field, identify the arithmetic objects, the automorphic data and the local comparison at unramified places. Use a ramified or archimedean place as an explicit test of what the construction omits. | Agreement of a numerical invariant or finitely many Euler factors is not a correspondence. An approach without a candidate functor or compatible local data stays exploratory. |

Start with **1 and 3 in parallel**: one establishes where numerical recovery
works, and the other looks for the earliest point where it fails. Run 2
before committing to 5. Use 4 only with a statement precise enough to rule
out a model. Use 6 to measure payoff, not to justify skipping the preceding
comparison tests.

## Model-assisted ideation

Use **Neon, Fable, and other available models** as independent contributors
when this backlog is picked up. These are proposed assignments, not claims
that any model has been run.

- **Neon, construction pass:** propose a minimal faithful probe family or a
  rank-one bridge. Return one sharply quantified lemma, its prerequisites,
  and the smallest worked example. Prefer a direct route with fewer
  prerequisites over a sweeping reformulation.
- **Fable, counterexample pass:** start from the same definitions but without
  the construction draft. Look for two inputs with identical probe data
  and different descent, local systems, extensions, or Hecke behavior.
  Give a minimal counterexample or explain which axiom rules it out.
- **Second pass, swap roles:** have each model challenge the other's result.
  Check what changes if the residue field, group, enrichment or notion of
  support changes. Keep disagreements in the ledger rather than resolving
  them by model vote.
- **Independent verification:** a separate proof pass checks the cited
  declarations and examples against the pinned Lean/Mathlib setup. Maintain
  the separation between `idea`, `counterexample`, `proved in a toy model`,
  `Lean-checked`, and `replaces a manuscript dependency`.

For each candidate, record:

1. Exact statement, hypotheses, sources and status.
2. Smallest positive example and first negative test.
3. Existing dependency it would remove, new ones it introduces, and the
   first missing comparison theorem.
4. One next experiment with a clear failure condition.

Measure simplification against the actual proof DAG: list prerequisites
removed and added, and compare the length of a readable proof of the
**same** statement at the **same** level of detail. Lean line count or
shorter exposition alone does not establish a mathematical reduction.
