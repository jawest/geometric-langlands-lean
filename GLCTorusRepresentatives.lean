import GLCTorusScaling
import GLCTorusProduct

/-! # Canonical representatives of every even Laurent total class -/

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
variable [CharZero k] {m : ℕ}

abbrev H (n : ℕ) := ↥((laurentTotal k).homology (2*n))

def cycleLift (n : ℕ) : (laurentTotal k).homology (2*n) ⟶ (laurentTotal k).cycles (2*n) :=
  (termToLaurent k (2*n)).inv ≫
    ((invariantTotal k).iCyclesIso (2*n) _ rfl (invariant_d k _ _)).inv ≫
      cyclesMap (totalInclusion k) (2*n)

theorem cycleLift_i (n : ℕ) :
    cycleLift k n ≫ (laurentTotal k).iCycles (2*n) =
      (termToLaurent k (2*n)).inv ≫ (totalInclusion k).f (2*n) := by
  rw [cycleLift, assoc, assoc, cyclesMap_i, iCyclesIso_inv_hom_id_assoc]

theorem cycleLift_π (n : ℕ) :
    cycleLift k n ≫ (laurentTotal k).homologyπ (2*n) = 𝟙 _ := by
  rw [cycleLift, assoc, assoc, ← homologyπ_naturality, ← assoc
    ((invariantTotal k).iCyclesIso (2*n) _ rfl (invariant_d k _ _)).inv]
  exact (termToLaurent k (2*n)).inv_hom_id

def canonical (x : H k n) : (laurentTotal k).X (2*n) :=
  ((totalInclusion k).f _).hom ((termToLaurent k (2*n)).inv.hom x)

theorem canonical_lift (x : H k n) :
    ((laurentTotal k).iCycles (2*n)).hom ((cycleLift k n).hom x) = canonical k x :=
  congrArg (fun t => ModuleCat.Hom.hom t x) (cycleLift_i k n)

def diagonalRep (x : H k n) : Actual k n :=
  ((((split (deRhamNerve k)).i.f n).f n).hom ((canonical k x).val n n)).val

omit [CharZero k] in
theorem readInclusion (z : Cell (N k) n n) :
    (((split (deRhamNerve k)).i.f n).f n).hom
      ((((normalizedMap (nerveInclusion k)).f n).f n).hom z) =
        includeTerm k n n (readCell k n n z) :=
  congrArg (fun t : N k ⟶ full (deRhamNerve k) => ((t.f n).f n).hom z)
    (normalized_i (nerveInclusion k))

theorem diagonal_formula (x : H k n) :
    diagonalRep k x = laurentCoord k n x • fixed k (top k n).val := by
  let y := (termToLaurent k (2*n)).inv.hom x
  have h : diagonalRep k x = fixed k (readTop k n y).val :=
    congrArg Subtype.val (readInclusion k (y.val n n))
  rw [h, ← top_ext k (readTop k n y)]
  change fixed k (laurentCoord k n x • (top k n).val) = _
  exact (fixed k).toLinearMap.map_smul _ _

def classOf (ω : Form k n n) : H k n := (laurentCoord k n).symm (coeff ω)

def fundamental (n : ℕ) : H k n := classOf k (volume k n)

theorem fundamental_ne_zero (n : ℕ) : fundamental k n ≠ 0 := by
  simp [fundamental, classOf, coeff, volume_basis]

/-- Product using the canonical representatives. See `cup_AW` for its form-level formula. -/
def cup (x : H k m) (y : H k n) : H k (m+n) :=
  (laurentCoord k _).symm ((-1:k)^(m*n) * laurentCoord k m x * laurentCoord k n y)

theorem cup_concat (ω : Form k m m) (η : Form k n n) :
    cup k (classOf k ω) (classOf k η) = classOf k (concat ω η) := by
  simp only [cup, classOf, LinearEquiv.apply_symm_apply, concat_coeff]

theorem cup_square : cup k (fundamental k 1) (fundamental k 1) = -fundamental k 2 := by
  unfold fundamental
  rw [cup_concat, generator_square]
  exact (laurentCoord k 2).symm.map_neg (coeff (volume k 2))

end
end GLCTorusTotal
