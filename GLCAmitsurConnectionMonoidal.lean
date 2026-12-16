import GLCAmitsurConnectionCoherence

/-!
# Symmetric monoidal descent for finite projectives with two connections

We forget to finite projective coactions to check coherence upstairs.
On invariants, the same diagrams are checked after forgetting to finite
projective modules. The tensor and scalar comparisons are the horizontal
isomorphisms on the actual equalizers.
-/

open CategoryTheory MonoidalCategory GLCAmitsurHorizontalCategory GLCAmitsurConnectionTensor

namespace GLCAmitsurConnectionMonoidal
noncomputable section
universe w u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {k : Type w} {A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {d : Directions k A} {e : Directions k B} (h : Compatible d e)

def finiteCover : ObjectProperty (Cover h) := fun P =>
  Module.Finite B P.obj.carrier ∧ Module.Projective B P.obj.carrier

abbrev Upstairs := (finiteCover h).FullSubcategory
abbrev Downstairs (d : Directions k A) := (finiteBase d).FullSubcategory

def coverForget : Upstairs h ⥤ GLCAmitsurMonoidal.Cover A B where
  obj P := ⟨P.obj.obj, P.property⟩
  map f := ((finiteCover h).ι.map f).hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance coverFaithful : (coverForget h).Faithful where
  map_injective p := CoverHom.ext p

def finiteForget (d : Directions k A) : Downstairs d ⥤ GLCAmitsurMonoidal.Base A where
  obj X := ⟨ModuleCat.of A X.obj.carrier, X.property⟩
  map f := ModuleCat.ofHom ((finiteBase d).ι.map f).hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance finiteFaithful : (finiteForget d).Faithful where
  map_injective p := BaseHom.ext (congrArg ModuleCat.Hom.hom
    (congrArg (GLCAmitsurMonoidal.base A).ι.map p))

/-- Lift a coaction isomorphism whose forward map has been identified
with a horizontal linear map. Its inverse is horizontal as well. -/
def liftIso (X Y : Upstairs h) (i : (coverForget h).obj X ≅ (coverForget h).obj Y)
    (f : X.obj.obj.carrier →ₗ[B] Y.obj.obj.carrier)
    (hf : ((GLCAmitsurMonoidal.cover A B).ι.map i.hom).hom = f)
    (p : Function.Semiconj f X.obj.first.op Y.obj.first.op)
    (q : Function.Semiconj f X.obj.second.op Y.obj.second.op) : X ≅ Y := by
  rw [← hf] at p q
  let j := (GLCAmitsurMonoidal.cover A B).ι.mapIso i
  let a : X.obj.obj.carrier ≃ₗ[B] Y.obj.obj.carrier :=
    { j.hom.hom with
      invFun := j.inv.hom
      left_inv := fun x => LinearMap.congr_fun
        (congrArg GLCAmitsurModuleCategory.Hom.hom j.hom_inv_id) x
      right_inv := fun y => LinearMap.congr_fun
        (congrArg GLCAmitsurModuleCategory.Hom.hom j.inv_hom_id) y }
  exact (finiteCover h).isoMk
    { hom := ⟨j.hom, p, q⟩
      inv := ⟨j.inv, symm_intertwines a p, symm_intertwines a q⟩
      hom_inv_id := CoverHom.ext j.hom_inv_id
      inv_hom_id := CoverHom.ext j.inv_hom_id }

variable [Module.FaithfullyFlat A B]

def times (X Y : Upstairs h) : Upstairs h :=
  ⟨coverTensor h X.obj Y.obj, (GLCAmitsurMonoidal.product
    ((coverForget h).obj X) ((coverForget h).obj Y)).property⟩

def timesMap {X X' Y Y' : Upstairs h} (f : X ⟶ X') (g : Y ⟶ Y') :
    times h X Y ⟶ times h X' Y' :=
  let a := (finiteCover h).ι.map f
  let b := (finiteCover h).ι.map g
  (show CoverHom (coverTensor h X.obj Y.obj) (coverTensor h X'.obj Y'.obj) from
    ⟨GLCAmitsurTensor.tensorMap X.obj.obj Y.obj.obj (P' := X'.obj.obj) (Q' := Y'.obj.obj)
       a.hom b.hom,
     map_horizontal X.obj.first Y.obj.first X'.obj.first Y'.obj.first
       a.hom.hom b.hom.hom a.first b.first,
     map_horizontal X.obj.second Y.obj.second X'.obj.second Y'.obj.second
       a.hom.hom b.hom.hom a.second b.second⟩)

def one : Upstairs h := ⟨coverUnit h, (GLCAmitsurMonoidal.one A B).property⟩

local notation "F" => coverForget h

instance coverStruct : MonoidalCategoryStruct (Upstairs h) where
  tensorObj := times h
  tensorHom f g := timesMap h f g
  whiskerLeft X _ _ f := timesMap h (𝟙 X) f
  whiskerRight f Y := timesMap h f (𝟙 Y)
  tensorUnit := one h
  associator X Y Z := liftIso h (times h (times h X Y) Z) (times h X (times h Y Z))
    (α_ ((F).obj X) ((F).obj Y) ((F).obj Z))
    (TensorProduct.assoc B X.obj.obj.carrier Y.obj.obj.carrier Z.obj.obj.carrier).toLinearMap
    (GLCAmitsurMonoidal.associator_hom ((F).obj X) ((F).obj Y) ((F).obj Z))
    (assoc_horizontal X.obj.first Y.obj.first Z.obj.first)
    (assoc_horizontal X.obj.second Y.obj.second Z.obj.second)
  leftUnitor X := liftIso h (times h (one h) X) X (λ_ ((F).obj X))
    (TensorProduct.lid B X.obj.obj.carrier).toLinearMap
    (GLCAmitsurMonoidal.leftUnitor_hom ((F).obj X))
    (lid_horizontal X.obj.first) (lid_horizontal X.obj.second)
  rightUnitor X := liftIso h (times h X (one h)) X (ρ_ ((F).obj X))
    (TensorProduct.rid B X.obj.obj.carrier).toLinearMap
    (GLCAmitsurMonoidal.rightUnitor_hom ((F).obj X))
    (rid_horizontal X.obj.first) (rid_horizontal X.obj.second)

section IdentityConstraints
variable {T : Type*} [Category T] [MonoidalCategory T]

private theorem assoc_id (X Y Z : T) :
    (α_ X Y Z).hom = (((Iso.refl ((X ⊗ Y) ⊗ Z)).symm ≪≫ ((Iso.refl (X ⊗ Y)).symm ⊗ Iso.refl Z))
      ≪≫ α_ X Y Z ≪≫ ((Iso.refl X ⊗ Iso.refl (Y ⊗ Z)) ≪≫ Iso.refl (X ⊗ (Y ⊗ Z)))).hom := by simp

private theorem lid_id (X : T) :
    (λ_ X).hom = (((Iso.refl _).symm ≪≫ ((Iso.refl (𝟙_ T)).symm ⊗ Iso.refl X))
      ≪≫ λ_ X).hom := by simp

private theorem rid_id (X : T) :
    (ρ_ X).hom = (((Iso.refl _).symm ≪≫ (Iso.refl X ⊗ (Iso.refl (𝟙_ T)).symm))
      ≪≫ ρ_ X).hom := by simp

end IdentityConstraints

def coverData : Monoidal.InducingFunctorData (coverForget h) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  associator_eq X Y Z := assoc_id ((F).obj X) ((F).obj Y) ((F).obj Z)
  leftUnitor_eq X := lid_id ((F).obj X)
  rightUnitor_eq X := rid_id ((F).obj X)

instance coverMonoidal : MonoidalCategory (Upstairs h) :=
  Monoidal.induced (coverForget h) (coverData h)

instance coverForgetMonoidal : (coverForget h).Monoidal :=
  Monoidal.fromInducedMonoidal (coverForget h) (coverData h)

def coverSwap (X Y : Upstairs h) : X ⊗ Y ≅ Y ⊗ X :=
  liftIso h (times h X Y) (times h Y X) (β_ ((F).obj X) ((F).obj Y))
    (TensorProduct.comm B X.obj.obj.carrier Y.obj.obj.carrier).toLinearMap rfl
    (swap_horizontal X.obj.first Y.obj.first) (swap_horizontal X.obj.second Y.obj.second)

instance coverBraided : BraidedCategory (Upstairs h) :=
  braidedCategoryOfFaithful (coverForget h) (coverSwap h) (fun _ _ => rfl)

instance coverForgetBraided : (coverForget h).Braided where
  braided _ _ := rfl

instance coverSymmetric : SymmetricCategory (Upstairs h) :=
  symmetricCategoryOfFaithful (coverForget h)

/-- Restrict the horizontal invariant functor to finite projective modules. -/
def descend : Upstairs h ⥤ Downstairs d :=
  (finiteBase d).lift ((finiteCover h).ι ⋙ fixed h) (fun X =>
    GLCFiniteDescent.finite_projective_invariants A B X.obj.obj.carrier X.obj.obj.datum
      X.property.1 X.property.2)

instance descendFull : (descend h).Full := by
  letI : (fixed h).Full := (equivalence h).fullyFaithfulInverse.full
  unfold descend
  infer_instance

instance descendFaithful : (descend h).Faithful := by
  letI : (fixed h).Faithful := (equivalence h).fullyFaithfulInverse.faithful
  unfold descend
  infer_instance

/-- The inverse on objects is witnessed by canonical scalar extension. -/
def extendFinite (X : Downstairs d) : Upstairs h := by
  refine ⟨extendObj h X.obj, ?_⟩
  obtain ⟨_, _⟩ := X.property
  change Module.Finite B (TensorProduct A B X.obj.carrier) ∧
    Module.Projective B (TensorProduct A B X.obj.carrier)
  exact ⟨inferInstance, inferInstance⟩

instance descendEquivalence : (descend h).IsEquivalence where
  essSurj := ⟨fun X =>
    ⟨extendFinite h X, ⟨(finiteBase d).isoMk (unitAt h X.obj).symm⟩⟩⟩

local notation "U" => GLCAmitsurMonoidal.descend A B

/-- All five coherence diagrams reduce to their underlying diagrams on
finite projective coactions. The comparisons themselves are horizontal. -/
def descentData : (descend h).CoreMonoidal where
  εIso := (finiteBase d).isoMk (invariantUnitIso h)
  μIso X Y := (finiteBase d).isoMk (invariantTensorIso h X.obj Y.obj)
  μIso_hom_natural_left f X := by
    apply (finiteForget d).map_injective
    exact Functor.LaxMonoidal.μ_natural_left U ((F).map f) ((F).obj X)
  μIso_hom_natural_right X f := by
    apply (finiteForget d).map_injective
    exact Functor.LaxMonoidal.μ_natural_right U ((F).obj X) ((F).map f)
  associativity X Y Z := by
    apply (finiteForget d).map_injective
    exact Functor.LaxMonoidal.associativity U ((F).obj X) ((F).obj Y) ((F).obj Z)
  left_unitality X := by
    apply (finiteForget d).map_injective
    exact Functor.LaxMonoidal.left_unitality U ((F).obj X)
  right_unitality X := by
    apply (finiteForget d).map_injective
    exact Functor.LaxMonoidal.right_unitality U ((F).obj X)

instance descendMonoidal : (descend h).Monoidal := (descentData h).toMonoidal

instance descendBraided : (descend h).Braided where
  braided X Y := by
    apply (finiteForget d).map_injective
    exact GLCAmitsurMonoidal.map_swap ((F).obj X) ((F).obj Y)

theorem mult_hom (X Y : Upstairs h) :
    ((finiteBase d).ι.map (Functor.LaxMonoidal.μ (descend h) X Y)).hom =
      (GLCAmitsurTensor.tensorIso X.obj.obj Y.obj.obj).toLinearMap := rfl

theorem unit_hom :
    ((finiteBase d).ι.map (Functor.LaxMonoidal.ε (descend h))).hom =
      (GLCAmitsurTensor.unitIso A B).toLinearMap := rfl

theorem associator_hom (X Y Z : Upstairs h) :
    ((finiteCover h).ι.map (α_ X Y Z).hom).hom.hom =
      (TensorProduct.assoc B X.obj.obj.carrier Y.obj.obj.carrier Z.obj.obj.carrier).toLinearMap :=
  GLCAmitsurMonoidal.associator_hom ((F).obj X) ((F).obj Y) ((F).obj Z)

theorem leftUnitor_hom (X : Upstairs h) :
    ((finiteCover h).ι.map (λ_ X).hom).hom.hom =
      (TensorProduct.lid B X.obj.obj.carrier).toLinearMap :=
  GLCAmitsurMonoidal.leftUnitor_hom ((F).obj X)

theorem rightUnitor_hom (X : Upstairs h) :
    ((finiteCover h).ι.map (ρ_ X).hom).hom.hom =
      (TensorProduct.rid B X.obj.obj.carrier).toLinearMap :=
  GLCAmitsurMonoidal.rightUnitor_hom ((F).obj X)

theorem braiding_hom (X Y : Upstairs h) :
    ((finiteCover h).ι.map (β_ X Y).hom).hom.hom =
      (TensorProduct.comm B X.obj.obj.carrier Y.obj.obj.carrier).toLinearMap := rfl

/-- The specified inverse extends scalars on objects and morphisms. -/
def extend : Downstairs d ⥤ Upstairs h where
  obj := extendFinite h
  map f := (scalarExtension h).map ((finiteBase d).ι.map f)
  map_id X := (scalarExtension h).map_id X.obj
  map_comp f g := (scalarExtension h).map_comp ((finiteBase d).ι.map f) ((finiteBase d).ι.map g)

/-- Restrict both horizontal round trips, retaining the actual scalar
extension as the inverse. -/
def descentEquiv : Upstairs h ≌ Downstairs d where
  functor := descend h
  inverse := extend h
  unitIso := NatIso.ofComponents (fun X => (finiteCover h).isoMk (counitAt h X.obj).symm)
    (fun f => (counitIso h).inv.naturality ((finiteCover h).ι.map f))
  counitIso := NatIso.ofComponents (fun X => (finiteBase d).isoMk (unitAt h X.obj).symm)
    (fun f => (unitIso h).inv.naturality ((finiteBase d).ι.map f))
  functor_unitIso_comp X := (equivalence h).symm.functor_unitIso_comp X.obj

instance descentEquivBraided : (descentEquiv h).functor.Braided :=
  inferInstanceAs (descend h).Braided

instance extensionMonoidal : (descentEquiv h).inverse.Monoidal :=
  (descentEquiv h).inverseMonoidal

instance monoidalEquivalence : (descentEquiv h).IsMonoidal := by
  letI := (descentEquiv h).inverseMonoidal
  infer_instance

/-- The counit detects the inverse braiding square after applying the
faithful forward functor. -/
private def inverseBraided {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (j : C ≌ D) [j.functor.Braided] [j.inverse.Monoidal] [j.IsMonoidal] :
    j.inverse.Braided where
  braided X Y := by
    have hn : j.functor.map (j.inverse.map (β_ X Y).hom) ≫ j.counitIso.hom.app (Y ⊗ X) =
        j.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
      j.counitIso.hom.naturality (β_ X Y).hom
    apply j.functor.map_injective
    apply (cancel_mono (j.counitIso.hom.app (Y ⊗ X))).mp
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hn, ← Category.assoc,
      j.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Category.assoc,
      Category.assoc, j.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
      Functor.map_braiding]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    exact congrArg (fun m => Functor.OplaxMonoidal.δ j.functor (j.inverse.obj X)
      (j.inverse.obj Y) ≫ m) (BraidedCategory.braiding_naturality
        (j.counitIso.hom.app X) (j.counitIso.hom.app Y))

instance extensionBraided : (descentEquiv h).inverse.Braided :=
  inverseBraided (descentEquiv h)

end
end GLCAmitsurConnectionMonoidal
