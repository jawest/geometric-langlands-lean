import GLCExteriorAugmentation
import GLCProjectiveHomotopy
import Mathlib.Algebra.Homology.Monoidal

/-! Exterior multiplication on the actual Mathlib tensor total complex.
The differential sign is the sign of the first homological degree. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Category
open HomologicalComplex ExteriorAlgebra GLCKoszulExterior GLCExteriorSplit
open GLCExteriorComplex GLCExteriorBaseChange
open scoped TensorProduct
namespace GLCExteriorTensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000

variable {R : Type u} [CommRing R] {V : Type u} [AddCommGroup V] [Module R V]

/-- The actual graded wedge is bilinear on each pair of homogeneous powers. -/
def wedgePair (i j : ℕ) : grade R V i →ₗ[R] grade R V j →ₗ[R] grade R V (i+j) where
  toFun x :=
    { toFun := fun y => gradeMul x y
      map_add' := by intro y z; apply Subtype.ext; exact mul_add _ _ _
      map_smul' := by intro r y; apply Subtype.ext; exact mul_smul_comm _ _ _ }
  map_add' x z := by
    ext y
    exact add_mul _ _ _
  map_smul' r x := by
    ext y
    exact smul_mul_assoc _ _ _

def wedgeTensor (i j : ℕ) : grade R V i ⊗[R] grade R V j →ₗ[R] grade R V (i+j) :=
  TensorProduct.lift (wedgePair i j)

theorem wedgeTensor_tmul (i j : ℕ) (x : grade R V i) (y : grade R V j) :
    (wedgeTensor i j (x ⊗ₜ[R] y) : E R V) = (x : E R V) * y := by
  rw [wedgeTensor,TensorProduct.lift.tmul]
  rfl

local instance curriedAdditive : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext Z
    change (f+g) ▷ Z = f ▷ Z + g ▷ Z
    simp

variable (l : Module.Dual R V)

abbrev totalTensor := tensorObj (complex l) (complex l)

def component (i j t : ℕ) (h : i+j=t) :
    (complex l).X i ⊗ (complex l).X j ⟶ (complex l).X t := by
  subst t
  exact ModuleCat.ofHom (wedgeTensor i j)

theorem component_read (i j t : ℕ) (h : i+j=t)
    (x : grade R V i) (y : grade R V j) :
    (Subtype.val (show grade R V t from component l i j t h (x ⊗ₜ[R] y))) = (x : E R V) * y := by
  subst t
  exact wedgeTensor_tmul i j x y

/-- Descend from the genuine coproduct of all tensor summands. -/
def wedgeF (t : ℕ) : (totalTensor l).X t ⟶ (complex l).X t :=
  mapBifunctorDesc (K₁:=complex l) (K₂:=complex l)
    (F:=curriedTensor (ModuleCat.{u} R)) (c:=ComplexShape.down ℕ)
    (fun i j h => component l i j t h)

theorem ι_wedgeF (i j t : ℕ) (h : i+j=t) :
    ιTensorObj (complex l) (complex l) i j t h ≫ wedgeF l t = component l i j t h :=
  ι_mapBifunctorDesc _ i j h

theorem wedgeF_read (i j t : ℕ) (h : i+j=t)
    (x : grade R V i) (y : grade R V j) :
    (Subtype.val (show grade R V t from wedgeF l t (ιTensorObj (complex l) (complex l) i j t h (x ⊗ₜ[R] y)))) =
      (x : E R V) * y := by
  change (Subtype.val (show grade R V t from (ιTensorObj (complex l) (complex l) i j t h ≫ wedgeF l t)
    (x ⊗ₜ[R] y))) = _
  rw [ι_wedgeF]
  exact component_read l i j t h x y

/-- The integer-unit action of the pinned total sign matches the ordinary
ring-valued sign in the exterior Leibniz identity. -/
theorem sign_smul (i : ℕ) (x : E R V) :
    ((-1 : ℤˣ)^i) • x = (-1 : R)^i • x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_smul,Units.neg_smul,one_smul,ih,pow_succ',mul_smul,neg_smul,one_smul]


/-- Contribution of the first differential on a tensor summand. -/
theorem d₁_read (i j n : ℕ) (h : i+j=n+1) (x : grade R V i) (y : grade R V j) :
    (Subtype.val (show grade R V n from
      wedgeF l n (mapBifunctor.d₁ (complex l) (complex l) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.down ℕ) i j n (x ⊗ₜ[R] y)))) = D l x * y := by
  cases i with
  | zero =>
    rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)]
    change (Subtype.val (show grade R V n from wedgeF l n 0)) = _
    rw [map_zero]
    change (0 : E R V) = D l x * y
    rw [(D_grade l x.property).2 rfl,zero_mul]
  | succ i =>
    have e : i+j=n := by omega
    have hrel : (ComplexShape.down ℕ).Rel (i+1) i := rfl
    have e' : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i,j) = n := e
    rw [mapBifunctor.d₁_eq (complex l) (complex l) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.down ℕ) hrel j n e']
    change (Subtype.val (show grade R V n from
      wedgeF l n (((1 : ℤˣ) • ((((complex l).d (i+1) i) ▷ (complex l).X j) ≫
        ιTensorObj (complex l) (complex l) i j n e)) (x ⊗ₜ[R] y)))) = _
    rw [one_smul]
    change (Subtype.val (show grade R V n from
      wedgeF l n (ιTensorObj (complex l) (complex l) i j n e ((((complex l).d (i+1) i) ▷ (complex l).X j) (x ⊗ₜ[R] y))))) = _
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply,differential]
    exact wedgeF_read l i j n e (diff l i x) y

theorem sign_morphism_eval {X Y : ModuleCat.{u} R} (n : ℕ) (g : X ⟶ Y) (x : X) :
    (((-1 : ℤˣ)^n) • g) x = ((-1 : ℤˣ)^n) • g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,mul_smul,Units.neg_smul,Units.neg_smul,one_smul,one_smul]
    change -((((-1 : ℤˣ)^n) • g) x) = -(((-1 : ℤˣ)^n) • g x)
    rw [ih]

theorem sign_morphism_map {X Y : ModuleCat.{u} R} (n : ℕ) (g : X ⟶ Y) (x : X) :
    g (((-1 : ℤˣ)^n) • x) = ((-1 : ℤˣ)^n) • g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,mul_smul,Units.neg_smul,Units.neg_smul,one_smul,one_smul,map_neg,ih]

/-- Contribution of the second differential includes the first-degree sign. -/
theorem d₂_read (i j n : ℕ) (h : i+j=n+1) (x : grade R V i) (y : grade R V j) :
    (Subtype.val (show grade R V n from
      wedgeF l n (mapBifunctor.d₂ (complex l) (complex l) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.down ℕ) i j n (x ⊗ₜ[R] y)))) =
      (-1 : R)^i • ((x : E R V) * D l y) := by
  cases j with
  | zero =>
    rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)]
    change (Subtype.val (show grade R V n from wedgeF l n 0)) = _
    rw [map_zero]
    change (0 : E R V) = _
    rw [(D_grade l y.property).2 rfl,mul_zero,smul_zero]
  | succ j =>
    have e : i+j=n := by omega
    have hrel : (ComplexShape.down ℕ).Rel (j+1) j := rfl
    have e' : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i,j) = n := e
    rw [mapBifunctor.d₂_eq (complex l) (complex l) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.down ℕ) i hrel n e']
    change (Subtype.val (show grade R V n from
      wedgeF l n ((((-1 : ℤˣ)^i) • (((complex l).X i ◁ (complex l).d (j+1) j) ≫
        ιTensorObj (complex l) (complex l) i j n e)) (x ⊗ₜ[R] y)))) = _
    rw [sign_morphism_eval, sign_morphism_map]
    change ((-1 : ℤˣ)^i) • (Subtype.val (show grade R V n from
      wedgeF l n (ιTensorObj (complex l) (complex l) i j n e
        (((complex l).X i ◁ (complex l).d (j+1) j) (x ⊗ₜ[R] y))))) = _
    rw [sign_smul,ModuleCat.MonoidalCategory.whiskerLeft_apply,differential,wedgeF_read]
    rfl

/-- Wedge is a genuine chain map on the nonnegative Mathlib tensor complex. -/
def multiplication : totalTensor l ⟶ complex l where
  f := wedgeF l
  comm' n m hn := by
    have en : n = m+1 := by change m+1=n at hn; exact hn.symm
    subst n
    apply mapBifunctor.hom_ext
    intro i j h
    change ιTensorObj (complex l) (complex l) i j (m+1) h ≫
      (wedgeF l (m+1) ≫ (complex l).d (m+1) m) =
      ιTensorObj (complex l) (complex l) i j (m+1) h ≫
        ((totalTensor l).d (m+1) m ≫ wedgeF l m)
    rw [← Category.assoc, ι_wedgeF, ← Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
      mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, Preadditive.add_comp]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    apply Subtype.ext
    rw [differential]
    change D l (Subtype.val (show grade R V (m+1) from component l i j (m+1) h (x ⊗ₜ[R] y))) =
      (Subtype.val (show grade R V m from wedgeF l m
        (mapBifunctor.d₁ (complex l) (complex l) (curriedTensor (ModuleCat.{u} R))
          (ComplexShape.down ℕ) i j m (x ⊗ₜ[R] y)))) +
      (Subtype.val (show grade R V m from wedgeF l m
        (mapBifunctor.d₂ (complex l) (complex l) (curriedTensor (ModuleCat.{u} R))
          (ComplexShape.down ℕ) i j m (x ⊗ₜ[R] y))))
    rw [component_read,d₁_read l i j m h,d₂_read l i j m h,D_leibniz l x.property]

theorem multiplication_read (i j t : ℕ) (h : i+j=t) (x : grade R V i) (y : grade R V j) :
    (Subtype.val (show grade R V t from (multiplication l).f t
      (ιTensorObj (complex l) (complex l) i j t h (x ⊗ₜ[R] y)))) = (x : E R V) * y :=
  wedgeF_read l i j t h x y

end
end GLCExteriorTensorProduct

namespace GLCExteriorTensorProduct
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Category
open HomologicalComplex GLCKoszulExterior GLCExteriorSplit GLCExteriorComplex
open GLCExteriorAugmentation GLCExteriorBaseChange
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] curriedAdditive
variable {R : Type u} [CommRing R]
variable (P Q : ChainComplex (ModuleCat.{u} R) ℕ)
variable [∀ i, Projective (P.X i)] [∀ i, Projective (Q.X i)]

/-- The tensor of two projective module terms is projective. -/
theorem tensorTermProjective (i j : ℕ) : Projective (P.X i ⊗ Q.X j) := by
  letI : Module.Projective R (P.X i) := IsProjective.iff_projective.mpr inferInstance
  letI : Module.Projective R (Q.X j) := IsProjective.iff_projective.mpr inferInstance
  exact IsProjective.iff_projective.mp inferInstance

/-- Each term of the actual tensor complex is projective, via the universal
property of the coproduct. No assertion of exactness of the tensor complex. -/
theorem totalTensorProjective (n : ℕ) : Projective ((tensorObj P Q).X n) where
  factors {Y Z} a e he := by
    classical
    letI (i j : ℕ) : Projective (P.X i ⊗ Q.X j) := tensorTermProjective P Q i j
    let g : ∀ (i j : ℕ) (h : i+j=n), P.X i ⊗ Q.X j ⟶ Y :=
      fun i j h => Projective.factorThru (ιTensorObj P Q i j n h ≫ a) e
    refine ⟨mapBifunctorDesc (K₁:=P) (K₂:=Q) (F:=curriedTensor (ModuleCat.{u} R))
      (c:=ComplexShape.down ℕ) g, ?_⟩
    apply mapBifunctor.hom_ext
    intro i j h
    rw [← Category.assoc,ι_mapBifunctorDesc]
    letI : Projective (((curriedTensor (ModuleCat.{u} R)).obj (P.X i)).obj (Q.X j)) := tensorTermProjective P Q i j
    exact Projective.factorThru_comp _ _

section Augment

open RingTheory.Sequence
variable {n : ℕ} (l : Module.Dual R (Fin n → R)) (I : Ideal R)
variable (hi : (I : Submodule R R) = LinearMap.range l) (hr : IsWeaklyRegular R (values l))

abbrev resolution := canonicalResolutionOfIdeal l I hi hr

/-- The product of degree-zero tensor summands agrees with ordinary
quotient multiplication under the actual augmentation. -/
theorem multiplication_aug (x y : grade R (Fin n → R) 0) :
    (resolution l I hi hr).π.f 0 ((multiplication l).f 0
      (ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] y))) =
      (show R ⧸ I from (resolution l I hi hr).π.f 0 x) *
        (show R ⧸ I from (resolution l I hi hr).π.f 0 y) := by
  have q : (resolution l I hi hr).π.f 0 = ModuleCat.ofHom (degreeZeroAug (V:=Fin n → R) I) :=
    chainAug_zero I l (mem_of_range l I hi)
  rw [q]
  change augmentation I (Subtype.val (show grade R (Fin n → R) 0 from
    (multiplication l).f 0 (ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] y)))) =
      augmentation (V:=Fin n → R) I x * augmentation (V:=Fin n → R) I y
  rw [multiplication_read,map_mul]

/-- Any actual chain map lifting the ordinary augmentation multiplication
is homotopic to wedge; no need for the tensor source to be exact. -/
def multiplication_compare (μ : totalTensor l ⟶ complex l)
    (hμ : ∀ x y : grade R (Fin n → R) 0,
      (resolution l I hi hr).π.f 0 (μ.f 0
        (ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] y))) =
      (show R ⧸ I from (resolution l I hi hr).π.f 0 x) *
        (show R ⧸ I from (resolution l I hi hr).π.f 0 y)) :
    Homotopy μ (multiplication l) := by
  let P₀ := resolution l I hi hr
  letI : ∀ i, Projective ((complex l).X i) := P₀.projective
  letI : ∀ i, Projective ((totalTensor l).X i) :=
    totalTensorProjective (complex l) (complex l)
  apply GLCProjectiveHomotopy.compare (Q:=P₀)
  apply mapBifunctor.hom_ext
  intro i j h
  have e : i+j=0 := h
  have ei : i=0 := by omega
  have ej : j=0 := by omega
  subst i; subst j
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  exact (hμ x y).trans (multiplication_aug l I hi hr x y).symm

/-- After tensoring with any coefficient module, homotopic multiplication
lifts induce exactly the same homology map. -/
theorem multiplication_homology_eq (μ : totalTensor l ⟶ complex l)
    (hμ : ∀ x y : grade R (Fin n → R) 0,
      (resolution l I hi hr).π.f 0 (μ.f 0
        (ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] y))) =
      (show R ⧸ I from (resolution l I hi hr).π.f 0 x) *
        (show R ⧸ I from (resolution l I hi hr).π.f 0 y))
    (B : ModuleCat.{u} R) (i : ℕ) :
    homologyMap (((GLCExteriorReduction.F B).mapHomologicalComplex (ComplexShape.down ℕ)).map μ) i =
      homologyMap (((GLCExteriorReduction.F B).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (multiplication l)) i :=
  ((GLCExteriorReduction.F B).mapHomotopy (multiplication_compare l I hi hr μ hμ)).homologyMap_eq i

/-- Scaling wedge gives a second genuine chain map. -/
def scaledMultiplication (r : R) : totalTensor l ⟶ complex l where
  f i := r • (multiplication l).f i
  comm' i j hij := by
    rw [Linear.smul_comp,Linear.comp_smul,(multiplication l).comm]

/-- Scaling by 1+r for r in the augmentation ideal lifts exactly the same
ordinary quotient multiplication. -/
theorem scaled_aug (r : R) (h : r ∈ I) (x y : grade R (Fin n → R) 0) :
    (resolution l I hi hr).π.f 0 ((scaledMultiplication l (1+r)).f 0
      (ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] y))) =
      (show R ⧸ I from (resolution l I hi hr).π.f 0 x) *
        (show R ⧸ I from (resolution l I hi hr).π.f 0 y) := by
  rw [← multiplication_aug l I hi hr x y]
  have q : (resolution l I hi hr).π.f 0 = ModuleCat.ofHom (degreeZeroAug (V:=Fin n → R) I) :=
    chainAug_zero I l (mem_of_range l I hi)
  rw [q]
  change degreeZeroAug I ((1+r) • (show grade R (Fin n → R) 0 from
    (multiplication l).f 0 (ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] y)))) = _
  rw [map_smul,add_smul,one_smul]
  have hz : ∀ b : R ⧸ I, r • b = 0 := by
    intro b
    change Ideal.Quotient.mk I r * b = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr h,zero_mul]
  rw [hz,add_zero]
  rfl

/-- A nonzero ideal element really changes the chain map before reduction.
Evaluation on the degree-zero unit tensor detects the difference. -/
theorem scaled_ne (r : R) (h : r ≠ 0) :
    scaledMultiplication l (1+r) ≠ multiplication l := by
  intro e
  let x := scalarGradeMap (V:=Fin n → R) (1:R)
  let v := ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] x)
  have q := congrArg (fun μ : totalTensor l ⟶ complex l => μ.f 0 v) e
  have w : (multiplication l).f 0 v = x := by
    apply Subtype.ext
    change (Subtype.val (show grade R (Fin n → R) 0 from
      (multiplication l).f 0 (ιTensorObj (complex l) (complex l) 0 0 0 rfl (x ⊗ₜ[R] x)))) = _
    rw [multiplication_read]
    change algebraMap R (E R (Fin n → R)) 1 * algebraMap R (E R (Fin n → R)) 1 =
      algebraMap R (E R (Fin n → R)) 1
    rw [map_one,mul_one]
  change (1+r) • (show grade R (Fin n → R) 0 from (multiplication l).f 0 v) =
    (show grade R (Fin n → R) 0 from (multiplication l).f 0 v) at q
  rw [w] at q
  have z := congrArg (scalarRead (V:=Fin n → R)) q
  change scalarRead ((1+r) • x) = scalarRead x at z
  rw [map_smul,smul_eq_mul,show scalarRead x = 1 from scalarRead_write 1,mul_one] at z
  exact h (add_left_cancel (show 1+r=1+0 from z.trans (add_zero _).symm))

end Augment
end
end GLCExteriorTensorProduct
