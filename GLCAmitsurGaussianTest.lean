import GLCAmitsurGaussian
import GLCAmitsurBarLinearImage
import GLCAmitsurNaturalityTripleTest

/-! Same normalized scalar controls as in the split example, now applied
to the actual tensor powers of ℚ[X]/(X²+1). Object maps are identities
and the arrow tracks vanish. Changing only the binary sign obstructs every
representative of the second class. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurGaussianTest
open GLCAmitsurGaussian GLCAmitsurCanonicalTracks.Test GLCAmitsurCofaceAlgebra
  GLCAmitsurBarPrism GLCAmitsurBarObstruction GLCAmitsurBarScalar
  GLCAmitsurBarRetract GLCAmitsurBarCycles GLCAmitsurNaturalityTriple
  GLCAmitsurNaturalityTriple.Test GLCAmitsurNaturalityCell
open SimplexCategory (δ)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] cover_nontrivial cover_flat

abbrev G := diagramOf B lines
abbrev R := tensorActions B lines
variable {i j k l : SimplexCategory}
local notation "α" => δ (n := 0) 0
local notation "β" => δ (n := 1) 0
local notation "γ" => δ (n := 2) 0

theorem live (a : i ⟶ j) : (G.map a).f 2 ≠ 0 := by
  intro h
  let u := SimplexCategory.const ⦋0⦌ i 0
  let v := SimplexCategory.const j ⦋0⦌ 0
  have eq : u ≫ a ≫ v = 𝟙 ⦋0⦌ :=
    (SimplexCategory.eq_const_to_zero _).trans SimplexCategory.const_eq_id
  have e := congrArg (fun z => (G.map z).f 2) eq
  simp only [Functor.map_comp, HomologicalComplex.comp_f, h, Limits.zero_comp,
    Limits.comp_zero] at e
  rw [G.map_id, HomologicalComplex.id_f] at e
  let x := (1 : power ℚ B 1) ⊗ₜ[ℚ] (1 : ℚ)
  have hx : x = 0 := (congrArg (fun z => z x) e).symm
  have hz := congrArg (GLCAmitsurSignedFaces.coefficientTensor ℚ B (ModuleCat.of ℚ ℚ) 1) hx
  rw [map_zero] at hz
  change (1 : B) ⊗ₜ[ℚ] ((1 : ℚ) • (1 : ℚ)) = 0 at hz
  rw [one_smul] at hz
  exact one_ne_zero (GLCAmitsurModule.unit_injective ℚ B ℚ
    (show GLCAmitsurModule.unit ℚ B ℚ 1 = GLCAmitsurModule.unit ℚ B ℚ 0 by
      rw [map_zero]; exact hz))

theorem flat_d (i : SimplexCategory) (m n : ℕ) : (G.obj i).d m n = 0 :=
  stage_d B d_zero i m n

variable (w : Coefficient)
def family : Family G G where
  app i := 𝟙 (G.obj i)
  squares := (stationaryFamily (𝟙 G)).squares
  binary := { face := fun {i j k} a b => {
    hom := fun m n => if n + 2 = m then w.val i.len j.len k.len • (G.map (a ≫ b)).f m else 0
    zero := fun _ _ h => if_neg h
    comm := by
      intro q
      rw [paste_hom, flat_d, flat_d]
      simp [stationaryFamily] } }
  left := by intros; funext m n; simp [w.left]
  right := by intros; funext m n; simp [w.right]

theorem read_pair (a : i ⟶ j) (b : j ⟶ k) (q : ℕ) :
    ((family w).binary.face a b).hom (q+2) q =
      w.val i.len j.len k.len • (G.map (a ≫ b)).f (q+2) := if_pos rfl

theorem scalar : coordinates (family w) ∈ compatible R R := by
  refine ⟨?_,fun _ _ _ => Submodule.zero_mem _,?_⟩
  · intro i
    change diagonal (𝟙 (G.obj i)) ∈ along R R (𝟙 i)
    rw [along_iff]
    intro r m n
    by_cases e : m = n
    · subst n
      rw [diagonal_apply, HomologicalComplex.id_f, Category.id_comp,
        Category.comp_id, change_id]
    · simp [diagonal, e]
  · intro i j k a b
    change ((family w).binary.face a b).hom ∈ along R R (a ≫ b)
    rw [along_iff]
    intro r m n
    by_cases e : n+2 = m
    · subst m
      rw [read_pair, Linear.comp_smul, Linear.smul_comp]
      apply congrArg (fun z => w.val i.len j.len k.len • z)
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro d x
      let φ := changeOf ℚ B (a ≫ b)
      change φ (r*d) ⊗ₜ[ℚ] x = (φ r * φ d) ⊗ₜ[ℚ] x
      rw [map_mul]
    · rw [((family w).binary.face a b).zero m n e, Limits.comp_zero, Limits.zero_comp]

def value := scalarClass R R (family w) (scalar w)

theorem read_defect (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) (q : ℕ) :
    defect (family w).binary a b c (q+2) q =
      alternating w i.len j.len k.len l.len • (G.map (a ≫ b ≫ c)).f (q+2) := by
  simp only [defect, read_pair, alternating, Linear.comp_smul, Linear.smul_comp,
    Functor.map_comp, HomologicalComplex.comp_f, Category.assoc, sub_smul, add_smul]
  rfl

theorem nonzero_pair : ((family unitFaces).binary.face α β).hom 2 0 ≠ 0 := by
  rw [read_pair unitFaces α β 0, short_value (by decide) (by decide) (by decide), one_smul]
  exact live (α ≫ β)

def extension : Ternary R R (family unitFaces) where
  fill := fun {i j k l} a b c => {
    hom := 0
    zero _ _ _ := rfl
    comm := by
      intro q
      rw [read_defect]
      have h : alternating unitFaces i.len j.len k.len l.len = 0 := by
        dsimp [alternating, unitFaces, coboundary]
        abel
      rw [h]
      simp [dThree] }
  scalar := by intros; exact Submodule.zero_mem _
  first := by intros; rfl
  mid := by intros; rfl
  last := by intros; rfl

theorem recovered_identity : value unitFaces = send B (𝟙 lines) := by
  apply GLCAmitsurBarLinear.reduce_to coeff (family unitFaces) coeff_one d_zero d_zero
    (scalar unitFaces) extension
  intro i
  change ((GLCAmitsurCanonicalCosimplicial.cosimplicialFunctor (B := B)).map (𝟙 lines)).app i =
    𝟙 (G.obj i)
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem positive : value unitFaces ≠ 0 := by
  rw [recovered_identity]
  intro h
  have z : send B (𝟙 lines) = send B (0 : lines ⟶ lines) := by
    rw [h, ← section_mk, map_zero, map_zero]
  obtain ⟨t⟩ := (GLCAmitsurBarLinear.send_iff coeff coeff_one _ _).mp z
  have he := t.comm 2
  dsimp [dNext, prevD] at he
  simp only [d_zero, Limits.comp_zero, Limits.zero_comp, HomologicalComplex.zero_f_apply,
    HomologicalComplex.id_f, add_zero] at he
  exact one_ne_zero (show (1 : ℚ) = 0 from congrArg (fun z => z (1 : ℚ)) he)

theorem signed_defect :
    defect (family flipped).binary α β γ 2 0 = (2 : ℚ) • (G.map (α ≫ β ≫ γ)).f 2 := by
  rw [read_defect flipped α β γ 0]
  have h : alternating flipped 0 1 2 3 = 2 := by
    norm_num [alternating, flipped, unitFaces, coboundary]
  exact congrArg (fun r : ℚ => r • (G.map (α ≫ β ≫ γ)).f 2) h

theorem blocked : ¬ Extends R R (value flipped) := by
  intro he
  obtain ⟨t,_⟩ := (zero_iff R R α β γ (family flipped) (scalar flipped)).mp
    ((extends_iff R R _).mp he α β γ)
  have h := t.comm 0
  rw [signed_defect, dThree, flat_d, flat_d, Limits.comp_zero, Limits.zero_comp, add_zero] at h
  exact smul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (live (α ≫ β ≫ γ)) h

/-- The two families agree on objects and arrows. Only the first belongs
to the restriction image, even allowing a different representative. -/
theorem contrast :
    (family unitFaces).app = (family flipped).app ∧
    (family unitFaces).squares = (family flipped).squares ∧
    value unitFaces ∈ LinearMap.range (sectionQ B lines lines) ∧
    value flipped ∉ LinearMap.range (sectionQ B lines lines) ∧
    value unitFaces ≠ value flipped := by
  have good : value unitFaces ∈ LinearMap.range (sectionQ B lines lines) :=
    ⟨(nulls lines lines).mkQ (𝟙 lines), recovered_identity.symm⟩
  have bad := mt (GLCAmitsurBarLinear.image_linear coeff coeff_one d_zero d_zero
    (value flipped)).mpr blocked
  exact ⟨rfl,rfl,good,bad,fun h => bad (h ▸ good)⟩

end
end GLCAmitsurGaussianTest
