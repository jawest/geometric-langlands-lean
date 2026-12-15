import GLCAmitsurAlgebraRoundTrip
import Mathlib.Algebra.Category.AlgebraCat.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Commutative algebras with multiplicative scalar-extension coactions

Base objects are commutative algebras with the morphisms of Mathlib's
`AlgebraCat`. On the cover, morphisms must also preserve the supplied
coaction. Scalar extension and invariants are defined before flatness.
-/

open CategoryTheory TensorProduct GLCAmitsurAlgebra
open GLCAmitsurRoundTrip (Preserves preserves_id preserves_comp)

namespace GLCAmitsurAlgebraCategory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The commutative objects of AlgebraCat A. -/
structure Base where
  carrier : Type u
  [ring : CommRing carrier]
  [alg : Algebra A carrier]

attribute [instance] Base.ring Base.alg

abbrev Base.of (R : Type u) [CommRing R] [Algebra A R] : Base A := ⟨R⟩

instance baseCategory : Category (Base A) where
  Hom X Y := AlgebraCat.of A X.carrier ⟶ AlgebraCat.of A Y.carrier
  id X := 𝟙 (AlgebraCat.of A X.carrier)
  comp f g := f ≫ g

/-- A commutative B-algebra with its A-algebra structure, tower and coaction. -/
structure Coact where
  carrier : Type u
  [ring : CommRing carrier]
  [algA : Algebra A carrier]
  [algB : Algebra B carrier]
  [tower : IsScalarTower A B carrier]
  datum : Datum A B carrier

attribute [instance] Coact.ring Coact.algA Coact.algB Coact.tower

variable {A B}

abbrev Coact.linear (X : Coact A B) := linearDatum A B X.carrier X.datum

/-- Preservation is the equation ρ' ∘ f = (1 ⊗ f) ∘ ρ on underlying elements. -/
@[ext] structure Hom (X Y : Coact A B) where
  hom : X.carrier →ₐ[B] Y.carrier
  comm : Preserves A B X.linear Y.linear hom.toLinearMap

instance coactCategory : Category (Coact A B) where
  Hom := Hom
  id X := ⟨AlgHom.id B X.carrier, preserves_id A B X.linear⟩
  comp f g := ⟨g.hom.comp f.hom, preserves_comp A B f.comm g.comm⟩

variable {X Y : Coact A B}

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- Restrict a coaction-preserving B-algebra map to the invariant subalgebras. -/
def restrict (f : X ⟶ Y) :
    invariants A B X.carrier X.datum →ₐ[A] invariants A B Y.carrier Y.datum :=
  ((f.hom.restrictScalars A).comp (invariants A B X.carrier X.datum).val).codRestrict _
    (fun x => (GLCAmitsurRoundTrip.mapInvariants A B f.hom.toLinearMap f.comm x).property)

variable (A B)

/-- Extension along A → B with its canonical multiplicative coaction. -/
def extend : Base A ⥤ Coact A B where
  obj R := ⟨B ⊗[A] R.carrier, canonical A B R.carrier⟩
  map f := ⟨Algebra.TensorProduct.map (AlgHom.id B B) f.hom,
    GLCAmitsurRoundTrip.canonical_preserves A B f.hom.toLinearMap⟩
  map_id R := by
    apply Hom.ext
    exact Algebra.TensorProduct.map_id
  map_comp f g := by
    apply Hom.ext
    exact Algebra.TensorProduct.map_comp (AlgHom.id B B) (AlgHom.id B B) g.hom f.hom

/-- Take the invariant subalgebra and restrict each morphism. -/
def fixed : Coact A B ⥤ Base A where
  obj X := Base.of A (invariants A B X.carrier X.datum)
  map f := AlgebraCat.ofHom (restrict f)
  map_id _ := rfl
  map_comp _ _ := rfl

section Unit
variable [Module.FaithfullyFlat A B]

/-- The unit at a base algebra is r ↦ 1 ⊗ r. -/
def unitAt (R : Base A) : R ≅ (fixed A B).obj ((extend A B).obj R) where
  hom := (baseEquiv A B R.carrier).toAlgebraIso.hom
  inv := (baseEquiv A B R.carrier).toAlgebraIso.inv
  hom_inv_id := (baseEquiv A B R.carrier).toAlgebraIso.hom_inv_id
  inv_hom_id := (baseEquiv A B R.carrier).toAlgebraIso.inv_hom_id

/-- The base round trip is natural for all A-algebra morphisms. -/
def unitIso : 𝟭 (Base A) ≅ extend A B ⋙ fixed A B :=
  NatIso.ofComponents (unitAt A B) (by
    intro R S f
    apply AlgebraCat.hom_ext
    exact (baseEquiv_natural A B f.hom).symm)

end Unit

section Counit
variable {A B}

-- No independent preservation assumption on the inverse is needed.
private theorem preserves_symm (e : X.carrier ≃ₐ[B] Y.carrier)
    (h : Preserves A B X.linear Y.linear e.toLinearMap) :
    Preserves A B Y.linear X.linear e.symm.toLinearMap := by
  intro y
  have hy := h (e.symm y)
  change Y.linear.rho (e (e.symm y)) = _ at hy
  rw [AlgEquiv.apply_symm_apply] at hy
  have hi : (e.symm.toLinearMap.restrictScalars A).comp (e.toLinearMap.restrictScalars A) =
      LinearMap.id := LinearMap.ext fun x => e.symm_apply_apply x
  have hc := AlgebraTensorModule.lTensor_comp (A := B) (M := B)
    (e.symm.toLinearMap.restrictScalars A)
    (e.toLinearMap.restrictScalars A)
  rw [hi, AlgebraTensorModule.lTensor_id] at hc
  rw [hy]
  exact LinearMap.congr_fun hc (X.linear.rho (e.symm y))

variable (A B) [Module.Flat A B]

private theorem recover_preserves (P : Coact A B) :
    Preserves A B ((extend A B).obj ((fixed A B).obj P)).linear P.linear
      (recover A B P.carrier P.datum).toLinearMap := by
  intro x
  exact AlgHom.congr_fun (recover_compatible A B P.carrier P.datum) x

/-- Flat recovery is an isomorphism in the category of coactions. -/
def counitAt (P : Coact A B) : (extend A B).obj ((fixed A B).obj P) ≅ P where
  hom := ⟨(recover A B P.carrier P.datum).toAlgHom, recover_preserves A B P⟩
  inv := ⟨(recover A B P.carrier P.datum).symm.toAlgHom,
    preserves_symm (X := (extend A B).obj ((fixed A B).obj P)) (Y := P)
      (recover A B P.carrier P.datum) (recover_preserves A B P)⟩
  hom_inv_id := hom_ext (recover A B P.carrier P.datum).symm_comp
  inv_hom_id := hom_ext (recover A B P.carrier P.datum).comp_symm

private theorem recover_natural {P Q : Coact A B} (f : P ⟶ Q) :
    (recover A B Q.carrier Q.datum).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id B B) (restrict f)) =
    f.hom.comp (recover A B P.carrier P.datum).toAlgHom := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b i =>
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_algHom,
      recover_tmul, map_mul, AlgHom.commutes, AlgHom.id_apply]
    rfl

/-- The recovery isomorphisms are natural for all coaction-preserving maps. -/
def counitIso : fixed A B ⋙ extend A B ≅ 𝟭 (Coact A B) :=
  NatIso.ofComponents (counitAt A B) (by
    intro P Q f
    exact hom_ext (recover_natural A B f))

end Counit

/-- Faithfully flat comparison for commutative algebras with the supplied
multiplicative scalar-extension coaction. The triangle is the algebra round trip. -/
def equivalence [Module.FaithfullyFlat A B] : Base A ≌ Coact A B where
  functor := extend A B
  inverse := fixed A B
  unitIso := unitIso A B
  counitIso := counitIso A B
  functor_unitIso_comp R := hom_ext (roundTrip A B R.carrier)

end
end GLCAmitsurAlgebraCategory
