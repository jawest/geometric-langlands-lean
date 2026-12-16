import GLCAmitsurConnectionDual
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duality in the two-direction horizontal categories

Evaluation and coevaluation are horizontal arrows between the actual
finite projective objects. Their descent squares use the given strong
monoidal structure and the canonical dual comparison.
-/

open CategoryTheory MonoidalCategory GLCAmitsurHorizontalCategory
open GLCAmitsurConnectionMonoidal GLCAmitsurConnectionTensor
open GLCAmitsurDual (ev coev onModule onDual triangle_module triangle_dual)

namespace GLCAmitsurConnectionDual
noncomputable section
universe w u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {k : Type w} {A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {d : Directions k A} {e : Directions k B}

local instance baseFinite (X : Downstairs d) : Module.Finite A X.obj.carrier := X.property.1
local instance baseProj (X : Downstairs d) : Module.Projective A X.obj.carrier := X.property.2

def baseDual (X : Downstairs d) : Downstairs d :=
  let M := X.obj.carrier
  let fin := GLCAffineFiniteProjective.finite_projective_of_contract_eq_id A (Module.Dual A M) M
    (ev A M) (TensorProduct.comm A M (Module.Dual A M) (coev A M)) (triangle_dual A M)
  ⟨{ carrier := Module.Dual A M
     first := dual X.obj.first
     second := dual X.obj.second
     comm := dual_commute X.obj.first X.obj.second d.comm X.obj.comm }, fin⟩

def baseEval (X : Downstairs d) : baseDual X ⊗ X ⟶ 𝟙_ (Downstairs d) :=
  (show BaseHom (baseTensor (baseDual X).obj X.obj) (baseUnit d) from
    ⟨ev A X.obj.carrier, evaluation_horizontal X.obj.first, evaluation_horizontal X.obj.second⟩)

def baseCoeval (X : Downstairs d) : 𝟙_ (Downstairs d) ⟶ X ⊗ baseDual X :=
  (show BaseHom (baseUnit d) (baseTensor X.obj (baseDual X).obj) from
    ⟨LinearMap.toSpanSingleton A _ (coev A X.obj.carrier),
     coevaluation_horizontal X.obj.first, coevaluation_horizontal X.obj.second⟩)

variable (h : Compatible d e) [Module.FaithfullyFlat A B] (X : Upstairs h)
local instance upFinite : Module.Finite B X.obj.obj.carrier := X.property.1
local instance upProj : Module.Projective B X.obj.obj.carrier := X.property.2

def upDual : Upstairs h :=
  ⟨coverDual h X.obj, GLCAmitsurDual.dual_finite_projective X.obj.obj⟩

def upEval : upDual h X ⊗ X ⟶ 𝟙_ (Upstairs h) :=
  (show CoverHom (coverTensor h (upDual h X).obj X.obj) (coverUnit h) from
    ⟨GLCAmitsurDual.evaluation X.obj.obj,
     evaluation_horizontal X.obj.first, evaluation_horizontal X.obj.second⟩)

def upCoeval : 𝟙_ (Upstairs h) ⟶ X ⊗ upDual h X :=
  (show CoverHom (coverUnit h) (coverTensor h X.obj (upDual h X).obj) from
    ⟨GLCAmitsurDual.coevaluation X.obj.obj,
     coevaluation_horizontal X.obj.first, coevaluation_horizontal X.obj.second⟩)

local notation "F" => GLCAmitsurConnectionMonoidal.descend h

/-- A horizontal isomorphism between the dual of invariants and the
invariants of the actual B-linear dual. -/
def compareDual : baseDual ((F).obj X) ≅ (F).obj (upDual h X) :=
  (finiteBase d).isoMk
    (baseIso (M := (baseDual ((F).obj X)).obj) (N := ((F).obj (upDual h X)).obj)
      (GLCAmitsurDual.dualIso X.obj.obj)
      (dualIso_horizontal h X.obj h.first X.obj.first X.obj.horizontal₁)
      (dualIso_horizontal h X.obj h.second X.obj.second X.obj.horizontal₂))

open Functor.LaxMonoidal in
theorem eval_descends :
    (compareDual h X).hom ▷ (F).obj X ≫ μ F (upDual h X) X ≫ (F).map (upEval h X) =
      baseEval ((F).obj X) ≫ ε F := by
  apply (finiteBase d).ι.map_injective
  exact BaseHom.ext (LinearMap.ext (GLCAmitsurDual.evaluation_descends X.obj.obj))

open Functor.LaxMonoidal in
theorem coeval_descends :
    ε F ≫ (F).map (upCoeval h X) =
      baseCoeval ((F).obj X) ≫ (F).obj X ◁ (compareDual h X).hom ≫ μ F X (upDual h X) := by
  apply (finiteBase d).ι.map_injective
  exact BaseHom.ext (LinearMap.ext (GLCAmitsurDual.coevaluation_descends X.obj.obj))

section Triangles
open TensorProduct
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

local notation "D" => Module.Dual R M

private theorem contractModule (z : M ⊗[R] D) (x : M) :
    TensorProduct.rid R M (TensorProduct.map LinearMap.id (ev R M)
      (TensorProduct.assoc R M D M (z ⊗ₜ[R] x))) = onModule R M z x := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb, LinearMap.add_apply]
  | tmul m f => rfl

private theorem contractDual (z : M ⊗[R] D) (f : D) :
    TensorProduct.lid R D (TensorProduct.map (ev R M) LinearMap.id
      ((TensorProduct.assoc R D M D).symm (f ⊗ₜ[R] z))) = onDual R M z f := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb, LinearMap.add_apply]
  | tmul m g => rfl

variable [Module.Finite R M] [Module.Projective R M]

private theorem zig (a : R) (x : M) :
    TensorProduct.rid R M (TensorProduct.map LinearMap.id (ev R M)
      (TensorProduct.assoc R M D M ((a • coev R M) ⊗ₜ[R] x))) = a • x := by
  rw [contractModule, map_smul, triangle_module]
  rfl

private theorem zag (f : D) (a : R) :
    TensorProduct.lid R D (TensorProduct.map (ev R M) LinearMap.id
      ((TensorProduct.assoc R D M D).symm (f ⊗ₜ[R] (a • coev R M)))) = a • f := by
  rw [contractDual, map_smul, triangle_dual]
  rfl

end Triangles

/-- The two triangle identities in the finite-projective horizontal base category. -/
def basePairing (M : Downstairs d) : ExactPairing M (baseDual M) where
  coevaluation' := baseCoeval M
  evaluation' := baseEval M
  coevaluation_evaluation' := by
    apply (cancel_mono (λ_ (baseDual M)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (finiteBase d).ι.map_injective
    exact BaseHom.ext (TensorProduct.ext' (zag A M.obj.carrier))
  evaluation_coevaluation' := by
    apply (cancel_mono (ρ_ M).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (finiteBase d).ι.map_injective
    exact BaseHom.ext (TensorProduct.ext' (zig A M.obj.carrier))

private def underlying {Y Z : Upstairs h} (f : Y ⟶ Z) :
    Y.obj.obj.carrier →ₗ[B] Z.obj.obj.carrier := ((finiteCover h).ι.map f).hom.hom

omit [Module.FaithfullyFlat A B] in
private theorem under_comp {Y Z T : Upstairs h} (f : Y ⟶ Z) (g : Z ⟶ T) :
    underlying h (f ≫ g) = (underlying h g).comp (underlying h f) := rfl

omit [Module.FaithfullyFlat A B] in
private theorem under_injective {Y Z : Upstairs h} {f g : Y ⟶ Z}
    (eq : underlying h f = underlying h g) : f = g :=
  (finiteCover h).ι.map_injective (CoverHom.ext (GLCAmitsurModuleCategory.Hom.ext eq))

private theorem under_assoc (Y Z : Upstairs h) :
    underlying h (α_ X Y Z).hom =
      (TensorProduct.assoc B X.obj.obj.carrier Y.obj.obj.carrier Z.obj.obj.carrier).toLinearMap :=
  associator_hom h X Y Z

private theorem under_assoc_inv (Y Z : Upstairs h) :
    underlying h (α_ X Y Z).inv =
      (TensorProduct.assoc B X.obj.obj.carrier Y.obj.obj.carrier Z.obj.obj.carrier).symm.toLinearMap := by
  let i := TensorProduct.assoc B X.obj.obj.carrier Y.obj.obj.carrier Z.obj.obj.carrier
  have he := under_comp h (α_ X Y Z).inv (α_ X Y Z).hom
  rw [Iso.inv_hom_id, under_assoc] at he
  refine LinearMap.ext fun x => i.injective ?_
  change _ = i (i.symm x)
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun he.symm x

private theorem under_lid :
    underlying h (λ_ X).hom = (TensorProduct.lid B X.obj.obj.carrier).toLinearMap :=
  leftUnitor_hom h X

private theorem under_rid :
    underlying h (ρ_ X).hom = (TensorProduct.rid B X.obj.obj.carrier).toLinearMap :=
  rightUnitor_hom h X

/-- The actual horizontal coaction maps form an exact pairing upstairs. -/
def upPairing : ExactPairing X (upDual h X) where
  coevaluation' := upCoeval h X
  evaluation' := upEval h X
  coevaluation_evaluation' := by
    apply (cancel_mono (λ_ (upDual h X)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply under_injective h
    simp only [under_comp, under_lid, under_rid, under_assoc_inv]
    exact TensorProduct.ext' (zag B X.obj.obj.carrier)
  evaluation_coevaluation' := by
    apply (cancel_mono (ρ_ X).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply under_injective h
    simp only [under_comp, under_lid, under_rid, under_assoc]
    exact TensorProduct.ext' (zig B X.obj.obj.carrier)

end
end GLCAmitsurConnectionDual
