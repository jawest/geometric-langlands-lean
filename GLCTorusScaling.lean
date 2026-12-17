import GLCTorusTop

/-! # Coordinate squaring on the normalized total cohomology

The two chain maps come from doubling the integral character lattice.
Compute on the invariant top wedge and transfer through naturality.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
open GLCTorusFrame GLCTorusAtlas
variable (k : Type u) [Field k] {n p q : ℕ}

open HomologicalComplex

def twice (n : ℕ) : W n →+ W n where
  toFun v := v + v
  map_zero' := zero_add _
  map_add' _ _ := add_add_add_comm _ _ _ _

theorem twice_comp {m : ℕ} (f : W m →+ W n) :
    (twice n).comp f = f.comp (twice m) :=
  AddMonoidHom.ext fun w => (map_add f w w).symm

def squareI : constantNerve k ⟶ constantNerve k where
  app a := invariantPull k (twice a.len)
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
      change wedgePull k (twice _) (wedgePull k (weights f) x.val) =
        wedgePull k (weights f) (wedgePull k (twice _) x.val)
      rw [← wedgePull_comp, ← wedgePull_comp, twice_comp]))

def squareL : deRhamNerve k ⟶ deRhamNerve k where
  app a := chainPull k (twice a.len)
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
      change actualPull k (twice _) (actualPull k (weights f) x.val) =
        actualPull k (weights f) (actualPull k (twice _) x.val)
      rw [← actualPull_comp, ← actualPull_comp, twice_comp]))

theorem double_cotangent (i : Fin n) :
    cotangent k (twice n) (Pi.basisFun k _ i) = (2 : k) • Pi.basisFun k _ i := by
  rw [← symbol_axis, cotangent_symbol]
  funext j
  simp [symbol, twice, two_mul]

theorem double_top (n : ℕ) :
    constantPull k (twice n) n (top k n) = (2 : k)^n • top k n := by
  rw [top, constant_wedge]
  have e := (exteriorPower.ιMulti k n).toMultilinearMap.map_smul_univ
    (fun _ => (2 : k)) (Pi.basisFun k (Fin n))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simpa only [Function.comp_def, double_cotangent] using e

theorem double_piece (x : InvPiece k n n) :
    constantPull k (twice n) n x = (2 : k)^n • x := by
  rw [← top_ext k x, map_smul, double_top, smul_comm]

def squareInvariant : invariantTotal k ⟶ invariantTotal k := onTotals (squareI k)
def squareLaurent : laurentTotal k ⟶ laurentTotal k := onTotals (squareL k)

theorem square_naturality :
    squareInvariant k ≫ totalInclusion k = totalInclusion k ≫ squareLaurent k := by
  have e : squareI k ≫ nerveInclusion k = nerveInclusion k ≫ squareL k := by
    apply NatTrans.ext
    funext a
    exact include_natural k (twice a.len)
  let F := normalizer (Col k) ⋙ totalFunctor k
  exact ((F.map_comp _ _).symm.trans (congrArg F.map e)).trans (F.map_comp _ _)

theorem double_cell (x : Cell (N k) n n) :
    readCell k n n ((((normalizedMap (squareI k)).f n).f n).hom x) =
      constantPull k (twice n) n (readCell k n n x) :=
  congrArg (fun t : N k ⟶ full (constantNerve k) => ((t.f n).f n).hom x)
    (normalized_i (squareI k))

theorem double_term (x : (invariantTotal k).X (2*n)) :
    ((squareInvariant k).f (2*n)).hom x = (2 : k)^n • x := by
  apply readTop_injective k n
  rw [map_smul]
  exact (double_cell k (x.val n n)).trans (double_piece k _)

theorem term_pi (n : ℕ) :
    (invariantTotal k).iCycles n ≫ (termToCohomology k n).hom =
      (invariantTotal k).homologyπ n := by
  rw [termToCohomology, Iso.trans_hom, Iso.symm_hom, ← assoc,
    iCyclesIso_hom_inv_id, id_comp]
  rfl

theorem homology_square [CharZero k] (n : ℕ) :
    (squareInvariant k).f n ≫ (termToLaurent k n).hom =
      (termToLaurent k n).hom ≫ homologyMap (squareLaurent k) n := by
  letI := inclusion_quasiIso k
  letI := (invariantTotal k).isIso_iCycles n _ rfl (invariant_d k _ _)
  apply (cancel_epi ((invariantTotal k).iCycles n)).mp
  change _ ≫ _ ≫ (termToCohomology k n).hom ≫ homologyMap (totalInclusion k) n =
    _ ≫ ((termToCohomology k n).hom ≫ homologyMap (totalInclusion k) n) ≫ _
  rw [← assoc, ← cyclesMap_i, assoc, ← assoc ((invariantTotal k).iCycles n), term_pi,
    ← homologyπ_naturality_assoc, assoc (termToCohomology k n).hom,
    ← assoc ((invariantTotal k).iCycles n), term_pi, ← homologyMap_comp, square_naturality,
    homologyMap_comp]

theorem square_scale [CharZero k] (x : (laurentTotal k).homology (2*n)) :
    (homologyMap (squareLaurent k) (2*n)).hom x = (2 : k)^n • x := by
  let e := termToLaurent k (2*n)
  have h : e.hom.hom (e.inv.hom x) = x :=
    congrArg (fun t => ModuleCat.Hom.hom t x) e.inv_hom_id
  have t := congrArg (fun f => ModuleCat.Hom.hom f (e.inv.hom x)) (homology_square k (2*n))
  change e.hom.hom (((squareInvariant k).f (2*n)).hom (e.inv.hom x)) =
    (homologyMap (squareLaurent k) (2*n)).hom (e.hom.hom (e.inv.hom x)) at t
  rw [double_term, map_smul, h] at t
  exact t.symm

end
end GLCTorusTotal
