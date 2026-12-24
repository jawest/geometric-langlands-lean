import GLCAmitsurBarScalarClass
import GLCAmitsurBarCyclesTest

/-! Tests over the split two-sheeted rational cover. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarScalarTest
open GLCAmitsurCanonicalTracks.Test GLCAmitsurCanonicalDiagram
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurBarScalar
  GLCAmitsurNaturalityCell.Test GLCAmitsurNaturalityTriple.Test
  GLCAmitsurBarCycles GLCAmitsurBarCyclesTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

theorem cover_flat : Module.FaithfullyFlat ℚ Cover := inferInstance

theorem cover_split (x : ℚ) : AlgHom.fst ℚ ℚ ℚ (algebraMap ℚ Cover x) = x :=
  (AlgHom.fst ℚ ℚ ℚ).commutes x

abbrev R := tensorActions Cover lines

theorem admissible (w : Coefficient) : coordinates (family w) ∈ compatible R R := by
  refine ⟨?_,?_,?_⟩
  · intro i
    change diagonal (𝟙 (D.obj i)) ∈ along R R (𝟙 i)
    rw [along_iff]
    intro r m n
    by_cases e : m = n
    · subst n
      rw [diagonal_apply, HomologicalComplex.id_f, Category.id_comp,
        Category.comp_id, change_id]
    · simp [diagonal, e]
  · intro i j a
    change ((weighted lengths).path a).hom ∈ along R R a
    rw [along_iff]
    intro r m n
    by_cases e : n + 1 = m
    · subst m
      exact weighted_action lengths a n r
    · rw [((weighted lengths).path a).zero m n e, Limits.comp_zero, Limits.zero_comp]
  · intro i j k a b
    change ((choices w).face a b).hom ∈ along R R (a ≫ b)
    rw [along_iff]
    intro r m n
    by_cases e : n + 2 = m
    · subst m
      rw [face_read, Linear.comp_smul, Linear.smul_comp]
      apply congrArg (fun z => w.val i.len j.len k.len • z)
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro d x
      let φ := changeOf ℚ Cover (a ≫ b)
      change φ (r*d) ⊗ₜ[ℚ] x = (φ r * φ d) ⊗ₜ[ℚ] x
      rw [map_mul]
    · rw [((choices w).face a b).zero m n e, Limits.comp_zero, Limits.zero_comp]

/-- A normalized base-linear family with the same object and arrow data.
For every pair, use slot zero instead of the specified composite. -/
def wrongChoices : GLCAmitsurNaturalityTriple.Binary (weighted lengths) where
  face := fun {i j k} a b => {
    hom := fun m n => if n+2 = m then unitFaces.val i.len j.len k.len •
      (D.map (SimplexCategory.const i k 0)).f m else 0
    zero := fun _ _ h => if_neg h
    comm := by
      intro q
      have e := (triangle_test lengths a b).mp (lengths_fill a b)
      rw [pasted_read, short_read, e, stage_zero, stage_zero]
      simp }

def wrongFamily : Family D D where
  app i := 𝟙 (D.obj i)
  squares := weighted lengths
  binary := wrongChoices
  left := by
    intro i j a
    funext m n
    simp [wrongChoices, unitFaces.left]
  right := by
    intro i j a
    funext m n
    simp [wrongChoices, unitFaces.right]

/-- Evaluate the two sheets differently. -/
theorem slot_separate : slot ℚ Cover 2 0 (1,0) ≠ slot ℚ Cover 2 1 (1,0) := by
  let φ : power ℚ Cover 1 →ₐ[ℚ] ℚ :=
    Algebra.TensorProduct.lift (AlgHom.snd ℚ ℚ ℚ) (AlgHom.id ℚ ℚ)
      (fun _ _ => Commute.all _ _)
  let ψ : power ℚ Cover 2 →ₐ[ℚ] ℚ :=
    Algebra.TensorProduct.lift (AlgHom.fst ℚ ℚ ℚ) φ (fun _ _ => Commute.all _ _)
  intro h
  have e := congrArg ψ h
  change (1:ℚ) * φ 1 = 1 * (0 * 1) at e
  rw [map_one, zero_mul, mul_zero, one_mul] at e
  exact one_ne_zero e

/-- [0] → [2] → [1] must send the unique input slot to slot one. -/
theorem wrong_pair : coordinates wrongFamily ∉ compatible R R := by
  intro h
  let a := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0
  let b := SimplexCategory.const ⦋2⦌ ⦋1⦌ 1
  let c := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have H := (along_iff R R (a ≫ b) _).mp (h.2.2 _ _ _ a b)
  let r : power ℚ Cover (⦋0⦌.len+1) := slot ℚ Cover (⦋0⦌.len+1) 0 (1,0)
  have q := H r 2 0
  have e : (coordinates wrongFamily).2.2 _ _ _ a b 2 0 = (D.map c).f 2 := by
    change unitFaces.val 0 2 1 • (D.map c).f 2 = _
    have v : unitFaces.val 0 2 1 = 1 := by norm_num [unitFaces, coboundary]
    rw [v, one_smul]
  rw [e] at q
  have v := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom q)
    ((1 : power ℚ Cover 1) ⊗ₜ[ℚ] (1:ℚ))
  change (changeOf ℚ Cover c (r*1)) ⊗ₜ[ℚ] (1:ℚ) =
    (changeOf ℚ Cover (a ≫ b) r * changeOf ℚ Cover c 1) ⊗ₜ[ℚ] (1:ℚ) at v
  have w := congrArg (TensorProduct.rid ℚ (power ℚ Cover 2)) v
  simp only [TensorProduct.rid_tmul, one_smul, map_one, mul_one] at w
  unfold changeOf r at w
  rw [mapSlots_slot, mapSlots_slot] at w
  exact slot_separate w

/-- The obstruction at the next simplex distinguishes these H⁰ classes
even after imposing the genuine stage scalar laws on all three columns. -/
theorem distinct : Distinct R R (family unitFaces) (admissible unitFaces)
    (family flipped) (admissible flipped) :=
  distinct_of_forget R R _ _ _ _ distinct_classes

end
end GLCAmitsurBarScalarTest
