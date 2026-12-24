import GLCAmitsurNaturalityCell
import GLCAmitsurCanonicalTracksTest

/-! A prescribed naturality track on the two-sheeted rational cover. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurNaturalityCell.Test
open GLCAmitsurCanonicalTracks.Test GLCAmitsurCanonicalDiagram
  GLCAmitsurCofaceAlgebra GLCAmitsurSignedFaces GLCAmitsurCanonicalCosimplicial
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

abbrev Cover := ℚ × ℚ
abbrev D := (cosimplicialFunctor (B := Cover)).obj lines
local notation "idAt" => (fun i => 𝟙 (D.obj i))
variable {i j k : SimplexCategory}

theorem stage_zero (i : SimplexCategory) (m n : ℕ) : (D.obj i).d m n = 0 := by
  let F := tensorFunctor (scalarObj (A := ℚ) (B := Cover) i.len)
  change F.map (lines.d m n) = 0
  rw [d_zero, Functor.map_zero]

/-- The generator at the vertex survives, so no simplex operator kills all
degree-one inputs. Detection uses the factorization of the identity of [0]. -/
theorem operator_nonzero (a : i ⟶ j) : (D.map a).f 1 ≠ 0 := by
  intro h
  let u := SimplexCategory.const ⦋0⦌ i 0
  let v := SimplexCategory.const j ⦋0⦌ 0
  have he : u ≫ a ≫ v = 𝟙 ⦋0⦌ :=
    (SimplexCategory.eq_const_to_zero _).trans SimplexCategory.const_eq_id
  have e := congrArg (fun z => (D.map z).f 1) he
  simp only [Functor.map_comp, HomologicalComplex.comp_f, h, Limits.zero_comp,
    Limits.comp_zero] at e
  rw [D.map_id, HomologicalComplex.id_f] at e
  let x := (1 : power ℚ Cover 1) ⊗ₜ[ℚ] (1 : ℚ)
  have hx : x = 0 := (congrArg (fun z => z x) e).symm
  have hz := congrArg (coefficientTensor ℚ Cover (ModuleCat.of ℚ ℚ) 1) hx
  rw [map_zero] at hz
  change (1 : Cover) ⊗ₜ[ℚ] ((1 : ℚ) • (1 : ℚ)) = 0 at hz
  rw [one_smul] at hz
  exact one_ne_zero (GLCAmitsurModule.unit_injective ℚ Cover ℚ
    (show GLCAmitsurModule.unit ℚ Cover ℚ 1 = GLCAmitsurModule.unit ℚ Cover ℚ 0 by
      rw [map_zero]; exact hz))

/-- Give each operator its own degree-lowering scalar while keeping every
objectwise map the identity. The only required normalization is at identities. -/
structure Weight where
  val : ∀ {i j : SimplexCategory}, (i ⟶ j) → ℚ
  unit : ∀ i, val (𝟙 i) = 0

variable (w : Weight)

def weighted : Squares D D idAt where
  path := fun {i j} a => {
    hom := fun m n => if n + 1 = m then w.val a • (D.map a).f m else 0
    zero := fun _ _ h => if_neg h
    comm := by
      intro q
      dsimp [dNext, prevD]
      simp [stage_zero] }
  unit := by
    intro i m n
    dsimp
    simp [w.unit]

theorem short_read (a : i ⟶ j) (q : ℕ) :
    ((weighted w).path a).hom (q+1) q = w.val a • (D.map a).f (q+1) :=
  if_pos rfl
/-- These chosen paths also respect the actual change of scalars along the
operator, so the failure below persists for semilinear paths. -/
theorem weighted_action (a : i ⟶ j) (q : ℕ) (r : power ℚ Cover (i.len + 1)) :
    (action lines i.len r).f (q+1) ≫ ((weighted w).path a).hom (q+1) q =
      ((weighted w).path a).hom (q+1) q ≫
      (action lines j.len
        (GLCAmitsurPowerMaps.mapSlots ℚ Cover _ _ a.toOrderHom r)).f q := by
  rw [short_read, Linear.comp_smul, Linear.smul_comp]
  apply congrArg (fun z => w.val a • z)
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  let φ := GLCAmitsurPowerMaps.mapSlots ℚ Cover _ _ a.toOrderHom
  change φ (r * b) ⊗ₜ[ℚ] x = (φ r * φ b) ⊗ₜ[ℚ] x
  rw [map_mul]


theorem pasted_read (a : i ⟶ j) (b : j ⟶ k) (q : ℕ) :
    (paste (weighted w) a b).hom (q+1) q =
      (w.val a + w.val b) • (D.map (a ≫ b)).f (q+1) := by
  rw [paste_hom, short_read, short_read, Linear.comp_smul, Linear.smul_comp,
    Functor.map_comp, HomologicalComplex.comp_f, add_comm (w.val a) (w.val b), add_smul]
  rfl

/-- Exact first obstruction on this family, for arbitrary simplex operators. -/
theorem triangle_test (a : i ⟶ j) (b : j ⟶ k) :
    Nonempty (Triangle (weighted w) a b) ↔ w.val a + w.val b = w.val (a ≫ b) := by
  constructor
  · rintro ⟨e⟩
    have h := e.comm 0
    rw [stage_zero, stage_zero, Limits.zero_comp, Limits.comp_zero, sub_zero,
      sub_eq_zero, pasted_read, short_read] at h
    exact smul_left_injective ℚ (operator_nonzero (a ≫ b)) h
  · intro eq
    refine ⟨⟨fun _ _ => 0, fun _ _ _ => rfl, ?_⟩⟩
    intro q
    rw [pasted_read, short_read, eq]
    simp


/-- Prescribing just one component along each generating face is sufficient
to force the long-edge value, with no scalar ansatz on the latter. -/
def OnSteps (s : Squares D D idAt) : Prop :=
  ∀ {i j : SimplexCategory} (a : i ⟶ j), j.len = i.len + 1 →
    (s.path a).hom 1 0 = ((weighted w).path a).hom 1 0

theorem forced {s : Squares D D idAt} (hs : OnSteps w s)
    (a : i ⟶ j) (b : j ⟶ k) (ha : j.len = i.len + 1) (hb : k.len = j.len + 1)
    (e : Triangle s a b) :
    (s.path (a ≫ b)).hom 1 0 = (w.val a + w.val b) • (D.map (a ≫ b)).f 1 := by
  have h := e.comm 0
  rw [stage_zero, stage_zero, Limits.zero_comp, Limits.comp_zero, sub_zero,
    sub_eq_zero] at h
  rw [← h, ← pasted_read w a b 0, paste_hom, paste_hom, hs a ha, hs b hb]

/-- Two coface factorizations force opposite answers at the common composite. -/
def signs : Weight where
  val := fun {i j} a => if i.len = 0 ∧ j.len = 1 then
      (if (a.toOrderHom 0).val = 0 then -1 else 1) else 0
  unit i := by
    split
    · omega
    · rfl

open SimplexCategory (δ)

theorem clash (s : Squares D D idAt) (hs : OnSteps signs s)
    (l : Triangle s (δ (n := 0) 0) (δ 2)) (r : Triangle s (δ (n := 0) 1) (δ 0)) :
    False := by
  have hl := forced signs hs _ _ rfl rfl l
  have hr := forced signs hs _ _ rfl rfl r
  have e : δ (n := 0) 0 ≫ δ 2 = δ (n := 0) 1 ≫ δ 0 :=
    SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)
  rw [e] at hl
  have bad := smul_left_injective ℚ (operator_nonzero (δ (n := 0) 1 ≫ δ 0))
    (hl.symm.trans hr)
  change (1 : ℚ) + 0 = -1 + 0 at bad
  simp only [add_zero] at bad
  exact (by decide : (1 : ℚ) ≠ -1) bad

theorem cannot_complete :
    ¬ ∃ s : Squares D D idAt, OnSteps signs s ∧
      ∀ {i j k : SimplexCategory} (a : i ⟶ j) (b : j ⟶ k), Nonempty (Triangle s a b) := by
  rintro ⟨s,hs,all⟩
  exact (all (δ (n := 0) 0) (δ 2)).elim fun l =>
    (all (δ (n := 0) 1) (δ 0)).elim (clash s hs l)

/-- Nonzero paths can pass every binary test. -/
def lengths : Weight where
  val := fun {i j} _ => (j.len : ℚ) - i.len
  unit _ := sub_self _

theorem lengths_fill (a : i ⟶ j) (b : j ⟶ k) :
    Nonempty (Triangle (weighted lengths) a b) := by
  apply (triangle_test lengths a b).mpr
  dsimp [lengths]
  abel

theorem lengths_nonzero : ((weighted lengths).path (δ (n := 0) 0)).hom 1 0 ≠ 0 := by
  rw [short_read lengths _ 0]
  change ((1 : ℚ) - 0) • (D.map (δ (n := 0) 0)).f 1 ≠ 0
  rw [sub_zero, one_smul]
  exact operator_nonzero _

end
end GLCAmitsurNaturalityCell.Test
