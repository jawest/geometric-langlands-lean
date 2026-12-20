import GLCTorusTwoResolution
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ZeroObject
namespace GLCTorusTwoDeterminant
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 20000

open GLCTorusFrame GLCTorusConormal GLCTorusTwoResolution GLCIdealResolution GLCIdealChange
variable (k : Type u) [Field k]
variable (f : A k →+* A k) (h : I k ≤ (I k).comap f)

/-- The two columns expressing the images of the ordered generators. -/
structure Columns where
  a : A k
  b : A k
  c : A k
  d : A k
  first : U k * a + V k * b = f (U k)
  second : U k * c + V k * d = f (V k)

include h in
theorem columns_exist : Nonempty (Columns k f) := by
  obtain ⟨p,hp⟩ := generators_surjective k ⟨f (U k), h (U_mem k)⟩
  obtain ⟨q,hq⟩ := generators_surjective k ⟨f (V k), h (V_mem k)⟩
  exact ⟨⟨p.1,p.2,q.1,q.2,congrArg Subtype.val hp,congrArg Subtype.val hq⟩⟩

def chosen : Columns k f := Classical.choice (columns_exist k f h)

variable (B : Columns k f)
def determinant : A k := B.a * B.d - B.b * B.c

def liftZero : A k × A k →ₛₗ[f] A k × A k where
  toFun p := (B.a * f p.1 + B.c * f p.2, B.b * f p.1 + B.d * f p.2)
  map_add' p q := by
    apply Prod.ext
    · change B.a*f (p.1+q.1)+B.c*f (p.2+q.2) = (B.a*f p.1+B.c*f p.2)+(B.a*f q.1+B.c*f q.2); simp only [map_add]; ring
    · change B.b*f (p.1+q.1)+B.d*f (p.2+q.2) = (B.b*f p.1+B.d*f p.2)+(B.b*f q.1+B.d*f q.2); simp only [map_add]; ring
  map_smul' r p := by
    change (B.a * f (r*p.1) + B.c * f (r*p.2), B.b * f (r*p.1) + B.d * f (r*p.2)) =
      (f r * (B.a*f p.1+B.c*f p.2), f r * (B.b*f p.1+B.d*f p.2))
    simp only [map_mul]
    congr 1 <;> ring

def liftOne : A k →ₛₗ[f] A k where
  toFun x := determinant k f B * f x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' r x := by change determinant k f B * f (r*x) = f r * (determinant k f B * f x); rw [map_mul]; ring

theorem lift_aug (p : A k × A k) :
    generators k (liftZero k f B p) = idealMap f (I k) (I k) h (generators k p) := by
  apply Subtype.ext
  change U k*(B.a*f p.1+B.c*f p.2)+V k*(B.b*f p.1+B.d*f p.2) =
    f (U k*p.1+V k*p.2)
  simp only [map_add,map_mul]
  rw [← B.first, ← B.second]
  ring

theorem lift_chain (x : A k) :
    syzygy k (liftOne k f B x) = liftZero k f B (syzygy k x) := by
  apply Prod.ext
  · change -V k*(determinant k f B * f x) = B.a * f (-V k*x) + B.c * f (U k*x)
    simp only [map_mul,map_neg]
    rw [← B.first, ← B.second]
    unfold determinant
    ring
  · change U k*(determinant k f B * f x) = B.b * f (-V k*x) + B.d * f (U k*x)
    simp only [map_mul,map_neg]
    rw [← B.first, ← B.second]
    unfold determinant
    ring

def chainLifts : Lifts f (I k) (I k) h (idealResolution k) (idealResolution k) where
  zero := liftZero k f B
  one := liftOne k f B
  aug := lift_aug k f h B
  chain := lift_chain k f B

abbrev C := Shift.idealTensorComplex (I k) (idealResolution k) (residueObj k)
abbrev S := (C k).sc' 2 1 0
abbrev res := ModuleCat.restrictScalars f

theorem zero_in : (S k).f = 0 := by
  change (residueTensor (I k)).map ((TwoTerm.complex (syzygy k)).d 2 1) = 0
  rw [TwoTerm.higher, CategoryTheory.Functor.map_zero]

theorem zero_out : (S k).g = 0 := by
  change (residueTensor (I k)).map ((TwoTerm.complex (syzygy k)).d 1 0) = 0
  rw [TwoTerm.first, syzygy_reduced_zero]

def windowMap : S k ⟶ (S k).map (res k f) where
  τ₁ := 0
  τ₂ := ModuleCat.semilinearMapAddEquiv f _ _ (reduce f (I k) (I k) h (liftOne k f B))
  τ₃ := ModuleCat.semilinearMapAddEquiv f _ _ (reduce f (I k) (I k) h (liftZero k f B))
  comm₁₂ := by simp only [ShortComplex.map_f, zero_in, CategoryTheory.Functor.map_zero, zero_comp, comp_zero]
  comm₂₃ := by simp only [ShortComplex.map_g, zero_out, CategoryTheory.Functor.map_zero, zero_comp, comp_zero]

abbrev T₂ := ((Tor (ModuleCat.{u} (A k)) 2).obj (residueObj k)).obj (residueObj k)

def toWindow : T₂ k ≅ (S k).homology :=
  Shift.dimensionShift (I k) (idealResolution k) (residueObj k) 0 ≪≫
    (idealResolution k).isoLeftDerivedObj (residueTensor (I k)) 1 ≪≫
    (C k).homologyIsoSc' 2 1 0 (by simp) (by simp)

def windowData := ShortComplex.LeftHomologyData.ofZeros (S k) (zero_in k) (zero_out k)

theorem restrict_zero_in : ((S k).map (res k f)).f = 0 := by
  rw [ShortComplex.map_f, zero_in, CategoryTheory.Functor.map_zero]

theorem restrict_zero_out : ((S k).map (res k f)).g = 0 := by
  rw [ShortComplex.map_g, zero_out, CategoryTheory.Functor.map_zero]

def targetData := ShortComplex.LeftHomologyData.ofZeros ((S k).map (res k f))
  (restrict_zero_in k f) (restrict_zero_out k f)

theorem topTensor_window :
    topTensorToTor k = (windowData k).homologyIso.inv ≫ (toWindow k).inv := by
  simp only [topTensorToTor, TwoTerm.H₁, toWindow, windowData, Iso.trans_inv, Category.assoc]
  rfl

/-- The target homology comparison is canonical: both differentials vanish,
so target homology is its restricted middle term, which identifies with Tor₂. -/
def targetToTor : ((S k).map (res k f)).homology ≅ (res k f).obj (T₂ k) :=
  (targetData k f).homologyIso ≪≫
    (res k f).mapIso ((windowData k).homologyIso.symm ≪≫ (toWindow k).symm)

/-- Actual Tor₂ action induced by the reduced chain window. -/
def induced : T₂ k ⟶ (res k f).obj (T₂ k) :=
  (toWindow k).hom ≫ ShortComplex.homologyMap (windowMap k f h B) ≫ (targetToTor k f).hom

def torAction : T₂ k →ₛₗ[f] T₂ k :=
  (ModuleCat.semilinearMapAddEquiv f _ _).symm (induced k f h B)

theorem window_action :
    ShortComplex.homologyMap (windowMap k f h B) ≫ (targetData k f).homologyIso.hom =
    (windowData k).homologyIso.hom ≫ (windowMap k f h B).τ₂ := by
  exact (ShortComplex.LeftHomologyMapData.ofZeros (windowMap k f h B) (zero_in k)
    (zero_out k) (restrict_zero_in k f) (restrict_zero_out k f)).homologyMap_comm

theorem induced_read :
    topTensorToTor k ≫ induced k f h B =
      (windowMap k f h B).τ₂ ≫ (res k f).map (topTensorToTor k) := by
  rw [topTensor_window, induced, targetToTor]
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
  rw [← Category.assoc (ShortComplex.homologyMap (windowMap k f h B)), window_action]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem windowMap_read (x : A k) :
    (windowMap k f h B).τ₂ ((1 : A k ⧸ I k) ⊗ₜ[A k] x) =
      (1 : A k ⧸ I k) ⊗ₜ[A k] (determinant k f B * f x) := by
  exact reduce_one f (I k) (I k) h (liftOne k f B) x

theorem action_tensor (x : A k) :
    torAction k f h B (topTensorToTor k ((1 : A k ⧸ I k) ⊗ₜ[A k] x)) =
      topTensorToTor k ((1 : A k ⧸ I k) ⊗ₜ[A k] (determinant k f B * f x)) := by
  change induced k f h B (topTensorToTor k ((1 : A k ⧸ I k) ⊗ₜ[A k] x)) = _
  rw [← ModuleCat.comp_apply, induced_read, ModuleCat.comp_apply]
  exact congrArg ((res k f).map (topTensorToTor k)) (windowMap_read k f h B x)

theorem action_top (B : Columns k f) :
    (torTwo k).hom (torAction k f h B (topClass k)) = Ideal.Quotient.mk (I k) (determinant k f B) := by
  rw [topClass, action_tensor, map_one, mul_one]
  rw [← ModuleCat.comp_apply, topTensor_read]
  exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply (M := residueObj k)
    (1 : A k ⧸ I k) (determinant k f B)).trans (by
    change Ideal.Quotient.mk (I k) (determinant k f B) * 1 = _
    rw [mul_one])

theorem action_field :
    residueField k ((torTwo k).hom (torAction k f h B (topClass k))) =
      augmentation k 2 (determinant k f B) := by rw [action_top, residueField_mk]

theorem column_read (p q : A k × A k) (e : generators k p = generators k q) :
    augmentation k 2 p.1 = augmentation k 2 q.1 ∧
    augmentation k 2 p.2 = augmentation k 2 q.2 := by
  have hz : generators k (p-q) = 0 := by rw [map_sub, e, sub_self]
  obtain ⟨x,hx⟩ := (syzygy_exact k (p-q)).1 hz
  have h₁ := congrArg Prod.fst hx
  have h₂ := congrArg Prod.snd hx
  change -V k*x = p.1-q.1 at h₁
  change U k*x = p.2-q.2 at h₂
  have hu : augmentation k 2 (U k) = 0 := U_mem k
  have hv : augmentation k 2 (V k) = 0 := V_mem k
  have l := congrArg (augmentation k 2) h₁
  have r := congrArg (augmentation k 2) h₂
  simp only [map_mul, map_neg, map_sub, hu, hv, neg_zero, zero_mul] at l r
  exact ⟨sub_eq_zero.mp l.symm, sub_eq_zero.mp r.symm⟩

theorem determinant_independent (B' : Columns k f) :
    augmentation k 2 (determinant k f B) = augmentation k 2 (determinant k f B') := by
  have e₁ : generators k (B.a,B.b) = generators k (B'.a,B'.b) :=
    Subtype.ext (B.first.trans B'.first.symm)
  have e₂ : generators k (B.c,B.d) = generators k (B'.c,B'.d) :=
    Subtype.ext (B.second.trans B'.second.symm)
  obtain ⟨ha,hb⟩ := column_read k _ _ e₁
  obtain ⟨hc,hd⟩ := column_read k _ _ e₂
  simp only [determinant, map_sub, map_mul, ha, hb, hc, hd]

theorem action_independent (B' : Columns k f) :
    torAction k f h B = torAction k f h B' := by
  apply LinearMap.ext
  intro z
  obtain ⟨t,rfl⟩ := (ModuleCat.epi_iff_surjective (topTensorToTor k)).1 (by
    rw [topTensor_window]; infer_instance) z
  obtain ⟨x,rfl⟩ := tensor_one_surjective (I k) (M:=A k) t
  rw [action_tensor, action_tensor]
  apply congrArg (topTensorToTor k)
  apply (ModuleCat.mono_iff_injective (ρ_ (residueObj k)).hom).1 inferInstance
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply (M := residueObj k) (1 : A k ⧸ I k),
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply (M := residueObj k) (1 : A k ⧸ I k)]
  change (Ideal.Quotient.mk (I k) (determinant k f B * f x)) * 1 =
    (Ideal.Quotient.mk (I k) (determinant k f B' * f x)) * 1
  rw [mul_one, mul_one]
  apply (residueField k).injective
  rw [residueField_mk, residueField_mk, map_mul, map_mul, determinant_independent k f B B']

section Torus
section Matrix
local instance (priority := 5) residue : Algebra (A k) k := (augmentation k 2).toRingHom.toAlgebra
attribute [local instance high] Semiring.toModule

theorem generator_coordinates (p : A k × A k) :
    coordinate k 2 0 ((I k).toCotangent (generators k p)) = augmentation k 2 p.1 ∧
    coordinate k 2 1 ((I k).toCotangent (generators k p)) = augmentation k 2 p.2 := by
  have e : generators k p = p.1 • equation k 2 (axis 0) + p.2 • equation k 2 (axis 1) := by
    apply Subtype.ext
    change U k*p.1+V k*p.2 = p.1*U k+p.2*V k
    ring
  rw [e]
  simp only [map_add, map_smul]
  simp only [← characterClass_read, coordinate_character, show (axis 0 : W 2) 0 = 1 by simp [axis],
    show (axis 0 : W 2) 1 = 0 by simp [axis],
    show (axis 1 : W 2) 0 = 0 by simp [axis],
    show (axis 1 : W 2) 1 = 1 by simp [axis], Int.cast_zero, Int.cast_one]
  change augmentation k 2 p.1 * 1 + augmentation k 2 p.2 * 0 = _ ∧
    augmentation k 2 p.1 * 0 + augmentation k 2 p.2 * 1 = _
  simp

theorem character_column_coordinates (L : W 2 →+ W 2)
    (B : Columns k (pull k 2 L).toRingHom) :
    augmentation k 2 B.a = (L (axis 0) 0 : k) ∧ augmentation k 2 B.b = (L (axis 0) 1 : k) ∧
    augmentation k 2 B.c = (L (axis 1) 0 : k) ∧ augmentation k 2 B.d = (L (axis 1) 1 : k) := by
  have e₁ : generators k (B.a,B.b) = equation k 2 (L (axis 0)) := by
    apply Subtype.ext
    change U k*B.a+V k*B.b = χ k (L (axis 0))-1
    rw [B.first]
    change pull k 2 L (χ k (axis 0) - 1) = _
    rw [map_sub, pull_χ, map_one]
  have e₂ : generators k (B.c,B.d) = equation k 2 (L (axis 1)) := by
    apply Subtype.ext
    change U k*B.c+V k*B.d = χ k (L (axis 1))-1
    rw [B.second]
    change pull k 2 L (χ k (axis 1) - 1) = _
    rw [map_sub, pull_χ, map_one]
  have h₁ := generator_coordinates k (B.a,B.b)
  have h₂ := generator_coordinates k (B.c,B.d)
  rw [e₁, ← characterClass_read, coordinate_character, coordinate_character] at h₁
  rw [e₂, ← characterClass_read, coordinate_character, coordinate_character] at h₂
  exact ⟨h₁.1.symm,h₁.2.symm,h₂.1.symm,h₂.2.symm⟩

theorem actual_weight_determinant (L : W 2 →+ W 2)
    (B : Columns k (pull k 2 L).toRingHom) :
    residueField k ((torTwo k).hom
      (torAction k (pull k 2 L).toRingHom (ideal_pull k 2 L) B (topClass k))) =
      (L (axis 0) 0 : k) * (L (axis 1) 1 : k) -
      (L (axis 0) 1 : k) * (L (axis 1) 0 : k) := by
  rw [action_field, determinant, map_sub, map_mul, map_mul]
  obtain ⟨ha,hb,hc,hd⟩ := character_column_coordinates k L B
  rw [ha,hb,hc,hd]

end Matrix

def shearCols : Columns k (pull k 2 shear).toRingHom where
  a := χ k (axis 1 : W 2)
  b := 1
  c := 0
  d := 1
  first := by
    change U k * χ k (axis 1 : W 2) + V k * 1 = pull k 2 shear (U k)
    rw [U, V, map_sub, pull_χ, shear_axis_zero, χ_add, map_one]
    ring
  second := by
    change U k*0+V k*1 = pull k 2 shear (V k)
    rw [V, map_sub, pull_χ, shear_axis_one, map_one]
    ring

def invertX : W 2 →+ W 2 where
  toFun w i := if i=0 then -w 0 else w 1
  map_zero' := by funext i; split <;> simp
  map_add' v w := by funext i; by_cases e : i=0 <;> simp [e, add_comm]

theorem invertX_axis0 : invertX (axis 0) = -axis 0 := by
  funext i
  fin_cases i <;> simp [invertX, axis]
theorem invertX_axis1 : invertX (axis 1) = axis 1 := by
  funext i
  fin_cases i <;> simp [invertX, axis]

def invertCols : Columns k (pull k 2 invertX).toRingHom where
  a := -χ k (-axis 0 : W 2)
  b := 0
  c := 0
  d := 1
  first := by
    change U k * (-χ k (-axis 0 : W 2)) + V k*0 = pull k 2 invertX (U k)
    rw [U, map_sub, pull_χ, invertX_axis0, map_one, mul_zero, add_zero, sub_mul, mul_neg,
      ← χ_add, add_neg_cancel, χ_zero, one_mul]
    ring
  second := by
    change U k*0+V k*1 = pull k 2 invertX (V k)
    rw [V, map_sub, pull_χ, invertX_axis1, map_one]
    ring

theorem square_axis0 : squareProject (axis 0) = axis 0 + axis 0 := by
  funext i
  fin_cases i <;> norm_num [squareProject, axis]
theorem square_axis1 : squareProject (axis 1) = 0 := by
  funext i
  fin_cases i <;> norm_num [squareProject, axis]

def squareCols : Columns k (pull k 2 squareProject).toRingHom where
  a := χ k (axis 0 : W 2) + 1
  b := 0
  c := 0
  d := 0
  first := by
    change U k*(χ k (axis 0 : W 2)+1)+V k*0 = pull k 2 squareProject (U k)
    rw [U, map_sub, pull_χ, square_axis0, χ_add, map_one]
    ring
  second := by
    change U k*0+V k*0 = pull k 2 squareProject (V k)
    rw [V, map_sub, pull_χ, square_axis1, χ_zero, map_one]
    ring

theorem shear_control :
    residueField k ((torTwo k).hom
      (torAction k (pull k 2 shear).toRingHom (ideal_pull k 2 shear) (shearCols k) (topClass k))) = 1 := by
  rw [action_field]
  simp [determinant, shearCols]

theorem invert_control :
    residueField k ((torTwo k).hom
      (torAction k (pull k 2 invertX).toRingHom (ideal_pull k 2 invertX) (invertCols k) (topClass k))) = -1 := by
  rw [action_field]
  simp [determinant, invertCols]

theorem square_control :
    torAction k (pull k 2 squareProject).toRingHom (ideal_pull k 2 squareProject)
      (squareCols k) (topClass k) = 0 := by
  apply (ModuleCat.mono_iff_injective (torTwo k).hom).1 inferInstance
  rw [action_top, map_zero]
  simp [determinant, squareCols]

theorem square_degree_difference :
    torAction ℚ (pull ℚ 2 squareProject).toRingHom (ideal_pull ℚ 2 squareProject)
      (squareCols ℚ) (topClass ℚ) = 0 ∧
    torusMap ℚ 2 2 squareProject (torCharacter ℚ 2 (axis 0)) ≠ 0 := by
  refine ⟨square_control ℚ, ?_⟩
  intro e
  have h := (squareProject_controls).1
  rw [e, map_zero, map_zero] at h
  norm_num at h

end Torus

end
end GLCTorusTwoDeterminant
