import GLCAmitsurCanonicalCartesian

/-! Functorial canonical strict diagrams and the ordinary descent unit. -/
open CategoryTheory TensorProduct
open scoped TensorProduct
namespace GLCAmitsurCanonicalFunctor
open GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows GLCAmitsurCanonicalDiagram
  GLCAmitsurCanonicalCartesian GLCAmitsurTotalNaturality GLCAmitsurCanonicalUnit
  GLCAmitsurAugmentation GLCAmitsurSignedFaces
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
local notation "up" => ComplexShape.up ℕ

def canonicalMap {X Y : Complex A} (f : X ⟶ Y) :
    Map (diagram (B := B) X) (diagram (B := B) Y) where
  comp p := ((tensorFunctor (scalarObj (A := A) (B := B) p)).mapHomologicalComplex up).map f
  face_comm p i := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl
  action_comm p a := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl

/-- Canonical extension lands in actual strict cartesian diagrams. -/
def canonical : Complex A ⥤ (Cartesian (A := A) (B := B)).FullSubcategory where
  obj := cartesian (B := B)
  map := canonicalMap (B := B)
  map_id X := by
    apply map_ext
    intro p
    let F := (tensorFunctor (scalarObj (A := A) (B := B) p)).mapHomologicalComplex up
    change F.map (𝟙 X) = 𝟙 (F.obj X)
    exact F.map_id X
  map_comp f g := by
    apply map_ext
    intro p
    let F := (tensorFunctor (scalarObj (A := A) (B := B) p)).mapHomologicalComplex up
    change F.map (f ≫ g) = F.map f ≫ F.map g
    exact F.map_comp f g

private abbrev baseDiagram : Complex A ⥤ Diagram A B :=
  canonical ⋙ (Cartesian (A := A) (B := B)).ι

/-- The transported canonical unit is inclusion of the genuine
degree-zero-column tensor generator. -/
theorem unit_read (X : Complex A) (q : ℕ) (x : X.X q) :
    (unit (B := B) X).f q x =
      (GLCAmitsurCohomologyRows.bicomplex (diagram (B := B) X)).ιTotal up 0 q q (Nat.zero_add q)
        ((1 : power A B 1) ⊗ₜ[A] x) := by
  let e := (HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up).mapIso
    (bicomplexIso (B := B) X)
  apply (ModuleCat.mono_iff_injective (e.hom.f q)).mp inferInstance
  have hu : (unit (B := B) X).f q ≫ e.hom.f q = (augmentation A B X).f q := by
    have h : unit (B := B) X ≫ e.hom = augmentation A B X := by
      unfold unit
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun g : X ⟶ GLCAmitsurAugmentation.total A B X => g.f q) h
  have hr := apply_comp_eq hu x
  change e.hom.f q ((unit (B := B) X).f q x) = _ at hr
  rw [hr]
  have hm := HomologicalComplex₂.ιTotal_map _ _ (bicomplexIso (B := B) X).hom (c₁₂ := up) 0 q q (Nat.zero_add q)
  have hv := apply_comp_eq_comp hm ((1 : power A B 1) ⊗ₜ[A] x)
  change e.hom.f q
    ((GLCAmitsurCohomologyRows.bicomplex (diagram (B := B) X)).ιTotal up 0 q q (Nat.zero_add q)
      ((1 : power A B 1) ⊗ₜ[A] x)) = _ at hv
  rw [hv]
  change (GLCAmitsurAugmentation.bicomplex A B X).ιTotal up 0 q q (Nat.zero_add q)
    ((1 : B) ⊗ₜ[A] x) =
    (GLCAmitsurAugmentation.bicomplex A B X).ιTotal up 0 q q (Nat.zero_add q)
      (coefficientTensor A B (X.X q) 1 (((1 : B) ⊗ₜ[A] (1 : A)) ⊗ₜ[A] x))
  rw [coefficientTensor_succ]
  change _ = (GLCAmitsurAugmentation.bicomplex A B X).ιTotal up 0 q q (Nat.zero_add q)
    ((1 : B) ⊗ₜ[A] ((1 : A) • x))
  rw [one_smul]

/-- Naturality of the actual unit on base chain maps. -/
theorem unit_natural {X Y : Complex A} (f : X ⟶ Y) :
    f ≫ unit (B := B) Y = unit (B := B) X ≫ totalMap (canonicalMap (B := B) f) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (unit (B := B) Y).f q (f.f q x) =
    (totalMap (canonicalMap (B := B) f)).f q ((unit (B := B) X).f q x)
  rw [unit_read, unit_read]
  have h := HomologicalComplex₂.ιTotal_map _ _ (bicomplexMap (canonicalMap (B := B) f))
    (c₁₂ := up) 0 q q (Nat.zero_add q)
  exact (apply_comp_eq_comp h ((1 : power A B 1) ⊗ₜ[A] x)).symm

def unitNat : 𝟭 (Complex A) ⟶ (baseDiagram : Complex A ⥤ Diagram A B) ⋙ totalFunctor where
  app := unit
  naturality := by
    intro X Y f
    exact unit_natural f

theorem unitNat_quasiIso [Module.FaithfullyFlat A B] (X : Complex A) :
    QuasiIso ((unitNat : _ ⟶ (baseDiagram : Complex A ⥤ Diagram A B) ⋙ totalFunctor).app X) :=
  unit_quasiIso (B := B) X

theorem totalMap_canonical_quasiIso_iff [Module.FaithfullyFlat A B]
    {X Y : Complex A} (f : X ⟶ Y) :
    QuasiIso (totalMap (canonicalMap (B := B) f)) ↔ QuasiIso f := by
  letI := unit_quasiIso (B := B) X
  letI := unit_quasiIso (B := B) Y
  rw [← quasiIso_iff_comp_left (unit (B := B) X) (totalMap (canonicalMap f)),
    ← unit_natural, quasiIso_iff_comp_right]

/-- The unit is a natural isomorphism after inverting quasi-isomorphisms
of base complexes. No localization of the diagram category is asserted. -/
def localizedUnit [Module.FaithfullyFlat A B] {V : Type u} [Category V]
    (L : Complex A ⥤ V)
    (hL : (HomologicalComplex.quasiIso (ModuleCat.{u} A) up).IsInvertedBy L) :
    (𝟭 (Complex A) ⋙ L) ≅ (((baseDiagram : Complex A ⥤ Diagram A B) ⋙ totalFunctor) ⋙ L) :=
  let τ := whiskerRight (unitNat (A := A) (B := B)) L
  NatIso.ofComponents (fun X => by
    haveI : IsIso (τ.app X) := hL _ (unit_quasiIso (B := B) X)
    exact asIso (τ.app X)) (fun f => τ.naturality f)

end
end GLCAmitsurCanonicalFunctor
