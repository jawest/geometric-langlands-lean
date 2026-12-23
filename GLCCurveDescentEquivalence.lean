import GLCCurveDescentRestriction

/-!
# Ordinary affine connection descent as an equivalence

The counit undoes the canonical tuple map. The unit is inverse to the
recovered charts. The inverse functor acts by scalar extension on arrows.
-/

open TensorProduct CategoryTheory
namespace GLCCurveDescent
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 95000

section Comparison
variable {C D : Type*} [Category C] [Category D]
  {F : C ⥤ D} (h : F.FullyFaithful) (G : D → C) (u : ∀ X, X ≅ F.obj (G X))

def liftInverse : D ⥤ C where
  obj := G
  map {X Y} f := h.preimage ((u X).inv ≫ f ≫ (u Y).hom)
  map_id X := by simp
  map_comp f g := by
    apply h.map_injective
    rw [Functor.map_comp, h.map_preimage, h.map_preimage, h.map_preimage]
    simp

def comparison : C ≌ D where
  functor := F
  inverse := liftInverse h G u
  unitIso := NatIso.ofComponents (fun X => h.preimageIso (u (F.obj X))) (by
    intro X Y f
    apply h.map_injective
    simp [liftInverse])
  counitIso := NatIso.ofComponents (fun X => (u X).symm) (by
    intro X Y f
    simp [liftInverse])
  functor_unitIso_comp X := by
    change F.map (h.preimage (u (F.obj X)).hom) ≫ (u (F.obj X)).inv = _
    rw [h.map_preimage, Iso.hom_inv_id]

end Comparison

universe u
variable (k : Type u) {A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)] [∀ i, Algebra k (R i)]
  [∀ i, IsScalarTower k A (R i)] (hs : Ideal.span s = ⊤)

def equivalence : Charts k R ≌ Global k A :=
  comparison (fullyFaithful k R hs) (restrictObj R) (fun X => tupleIso R X hs)

variable {k}
theorem counit_inverse (X : Global k A) (m : X.M) (i : s) :
    ((Arrow.lin ((equivalence k R hs).counitIso.inv.app X) m :
      Fixed (restrictObj R X)).val i) = 1 ⊗ₜ[A] m := rfl

theorem unit_inverse (X : Charts k R) (i : s) :
    Family.lin ((equivalence k R hs).unitIso.inv.app X) i = (patch X i).toLinearMap := by
  let D := descend k R hs
  let Y := restrictObj R (realize hs X)
  let e := tupleIso R (realize hs X) hs
  let a : Family Y X := (fullyFaithful k R hs).preimage (X := Y) (Y := X) e.inv
  change a.lin i = _
  have h : D.map a = e.inv := (fullyFaithful k R hs).map_preimage _
  apply LinearMap.ext
  intro t
  change a.lin i (show R i ⊗[A] Fixed X from t) = patch X i t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => rw [map_add, ht, hu, map_add]
  | tmul b m =>
    have h' : e.hom ≫ D.map a = 𝟙 (realize hs X) :=
      (congrArg (fun z => e.hom ≫ z) h).trans e.hom_inv_id
    have h₁ := congrArg (fun z => (Arrow.lin z m : Fixed X).val i) h'
    change a.lin i (1 ⊗ₜ[A] m) = m.val i at h₁
    have he : b ⊗ₜ[A] m = b • ((1 : R i) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    erw [he, map_smul, h₁, map_smul, project]

theorem inverse_map {X Y : Global k A} (f : X ⟶ Y) (i : s) :
    Family.lin ((equivalence k R hs).inverse.map f) i = (Arrow.lin f).baseChange (R i) := by
  let a : Family (restrictObj R X) (restrictObj R Y) := (equivalence k R hs).inverse.map f
  let e := (equivalence k R hs).counitIso
  have hn := e.inv.naturality f
  apply LinearMap.ext
  intro t
  change a.lin i (show R i ⊗[A] X.M from t) = (Arrow.lin f).baseChange (R i) t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => rw [map_add, ht, hu, map_add]
  | tmul b m =>
    have h := congrArg (fun z => (Arrow.lin z m : Fixed (restrictObj R Y)).val i) hn
    change (1 : R i) ⊗ₜ[A] Arrow.lin f m = a.lin i (1 ⊗ₜ[A] m) at h
    have he : b ⊗ₜ[A] m = b • ((1 : R i) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    erw [he, map_smul, ← h, map_smul, LinearMap.baseChange_tmul]

end
end GLCCurveDescent
