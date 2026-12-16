import GLCAmitsurConnectionTensor
import GLCAmitsurMonoidal

/-!
# Horizontal tensor constraints

The ordinary associator, unitors and factor swap intertwine the Leibniz
sums in each direction. Forgetting the operators reflects coherence.
-/

open CategoryTheory MonoidalCategory GLCAmitsurConnection GLCAmitsurHorizontalCategory
open GLCAmitsurConnectionTensor

namespace GLCAmitsurConnectionMonoidal
noncomputable section
universe w u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type w} {A : Type u} [CommRing k] [CommRing A] [Algebra k A]

section Linear
open TensorProduct
variable {δ : Derivation k A A}
  {M N L : Type u} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
  (C : Connection δ M) (D : Connection δ N) (E : Connection δ L)

theorem assoc_horizontal :
    Function.Semiconj (TensorProduct.assoc A M N L)
      (product (product C D) E).op (product C (product D E)).op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x l =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul m n =>
      simp only [product_tmul, add_tmul, tmul_add, map_add, assoc_tmul, add_assoc]

theorem lid_horizontal :
    Function.Semiconj (TensorProduct.lid A M) (product (regular δ) C).op C.op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [product_tmul, map_add, lid_tmul, lid_tmul, lid_tmul, C.leibniz]
    rfl

theorem rid_horizontal :
    Function.Semiconj (TensorProduct.rid A M) (product C (regular δ)).op C.op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m a =>
    rw [product_tmul, map_add, rid_tmul, rid_tmul, rid_tmul, C.leibniz, add_comm]
    rfl

theorem swap_horizontal :
    Function.Semiconj (TensorProduct.comm A M N) (product C D).op (product D C).op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n =>
    rw [product_tmul, map_add, comm_tmul, comm_tmul, comm_tmul, product_tmul, add_comm]

theorem map_horizontal {M' N' : Type u}
    [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
    [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
    (C' : Connection δ M') (D' : Connection δ N') (f : M →ₗ[A] M') (g : N →ₗ[A] N')
    (hf : Function.Semiconj f C.op C'.op) (hg : Function.Semiconj g D.op D'.op) :
    Function.Semiconj (TensorProduct.map f g) (product C D).op (product C' D').op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n => simp only [product_tmul, map_add, map_tmul, hf m, hg n]

end Linear

variable {d : Directions k A}

def baseMap {X X' Y Y' : Base.{w,u,u} d} (f : BaseHom X X') (g : BaseHom Y Y') :
    BaseHom (baseTensor X Y) (baseTensor X' Y') :=
  ⟨TensorProduct.map f.hom g.hom,
    map_horizontal X.first Y.first X'.first Y'.first f.hom g.hom f.first g.first,
    map_horizontal X.second Y.second X'.second Y'.second f.hom g.hom f.second g.second⟩

instance baseStruct : MonoidalCategoryStruct (Base.{w,u,u} d) where
  tensorObj := baseTensor
  tensorHom f g := baseMap f g
  whiskerLeft X _ _ f := baseMap (𝟙 X) f
  whiskerRight f Y := baseMap f (𝟙 Y)
  tensorUnit := baseUnit d
  associator X Y Z := baseIso (TensorProduct.assoc A X.carrier Y.carrier Z.carrier)
    (assoc_horizontal X.first Y.first Z.first) (assoc_horizontal X.second Y.second Z.second)
  leftUnitor X := baseIso (TensorProduct.lid A X.carrier)
    (lid_horizontal X.first) (lid_horizontal X.second)
  rightUnitor X := baseIso (TensorProduct.rid A X.carrier)
    (rid_horizontal X.first) (rid_horizontal X.second)

def baseForget (d : Directions k A) : Base.{w,u,u} d ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A M.carrier
  map f := ModuleCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance baseFaithful : (baseForget d).Faithful where
  map_injective h := BaseHom.ext (congrArg ModuleCat.Hom.hom h)

def baseData (d : Directions k A) : Monoidal.InducingFunctorData (baseForget d) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  associator_eq _ _ _ := by
    apply ModuleCat.hom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  leftUnitor_eq _ := by
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  rightUnitor_eq _ := by
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl

instance baseMonoidal : MonoidalCategory (Base.{w,u,u} d) :=
  Monoidal.induced (baseForget d) (baseData d)

instance baseForgetMonoidal : (baseForget d).Monoidal :=
  Monoidal.fromInducedMonoidal (baseForget d) (baseData d)

def baseSwap (X Y : Base.{w,u,u} d) : X ⊗ Y ≅ Y ⊗ X :=
  baseIso (TensorProduct.comm A X.carrier Y.carrier)
    (swap_horizontal X.first Y.first) (swap_horizontal X.second Y.second)

instance baseBraided : BraidedCategory (Base.{w,u,u} d) :=
  braidedCategoryOfFaithful (baseForget d) baseSwap (fun _ _ => rfl)

instance baseForgetBraided : (baseForget d).Braided where
  braided _ _ := rfl

instance baseSymmetric : SymmetricCategory (Base.{w,u,u} d) :=
  symmetricCategoryOfFaithful (baseForget d)

def finiteBase (d : Directions k A) : ObjectProperty (Base.{w,u,u} d) := fun X =>
  Module.Finite A X.carrier ∧ Module.Projective A X.carrier

instance finiteBaseMonoidal : (finiteBase d).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩
  prop_tensor M N h j := by
    obtain ⟨_, _⟩ := h
    obtain ⟨_, _⟩ := j
    change Module.Finite A (TensorProduct A M.carrier N.carrier) ∧
      Module.Projective A (TensorProduct A M.carrier N.carrier)
    exact ⟨inferInstance, inferInstance⟩

end
end GLCAmitsurConnectionMonoidal
