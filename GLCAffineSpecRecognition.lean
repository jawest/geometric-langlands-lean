import GLCAffineCechAlgebraConverse
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Recognizing an affine overlap algebra isomorphism on spectra

The input consists of an isomorphism from the second scheme pullback
to the first and its equality over the double overlap. Full faithfulness
of Spec recovers an algebra isomorphism in the opposite direction.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineOverlapModule GLCAffineCechAlgebra
open GLCAffineCechAlgebraConverse
open Algebra.TensorProduct (includeLeftRingHom includeRight)

namespace GLCAffineSpecRecognition
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 500

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C]

local notation "L" => (B ⊗[A] B)
local notation "R" => RightRing A B
local notation "U" => (L ⊗[B] C)
local notation "V" => (R ⊗[B] C)
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "P₁" => pullbackSpecIso B L C
local notation "P₂" => pullbackSpecIso B R C
attribute [local instance] GLCAffineCechAlgebra.overlapAlgebra

/-- Actual isomorphisms over the double overlap, directed from second to first. -/
abbrev OverIso :=
  {e : pullback (second A B) p ≅ pullback (first A B) p //
    e.hom ≫ pullback.fst (first A B) p = pullback.fst (second A B) p}

variable (e : OverIso A B C)

/-- Pass from the two pullbacks to the spectra of their tensor models. -/
def affine : Spec (CommRingCat.of V) ≅ Spec (CommRingCat.of U) :=
  (P₂).symm ≪≫ e.val ≪≫ P₁

private def ringIso : CommRingCat.of U ≅ CommRingCat.of V where
  hom := Spec.preimage (affine A B C e).hom
  inv := Spec.preimage (affine A B C e).inv
  hom_inv_id := by rw [← Spec.preimage_comp, Iso.inv_hom_id, Spec.preimage_id]
  inv_hom_id := by rw [← Spec.preimage_comp, Iso.hom_inv_id, Spec.preimage_id]

/-- The equation over the overlap recovers the required scalar equality. -/
theorem preimage_over :
    CommRingCat.ofHom (includeLeftRingHom : L →+* U) ≫
      Spec.preimage (affine A B C e).hom =
      CommRingCat.ofHom (includeLeftRingHom : R →+* V) := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, affine, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Category.assoc, pullbackSpecIso_hom_fst]
  exact (congrArg (fun g => (P₂).inv ≫ g) e.property).trans (pullbackSpecIso_inv_fst B R C)

/-- The coordinate algebra isomorphism is linear over the same overlap ring. -/
def toAlgebra : U ≃ₐ[L] V :=
  AlgEquiv.ofRingEquiv (f := (ringIso A B C e).commRingCatIsoToRingEquiv)
    (fun z => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (preimage_over A B C e)) z)

theorem toAlgebra_hom :
    CommRingCat.ofHom (toAlgebra A B C e).toRingEquiv.toRingHom =
      Spec.preimage (affine A B C e).hom := rfl

variable (φ : ((B ⊗[A] B) ⊗[B] C) ≃ₐ[B ⊗[A] B] (RightRing A B ⊗[B] C))

private theorem over_eq :
    Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (includeLeftRingHom : L →+* U)) =
      Spec.map (CommRingCat.ofHom (includeLeftRingHom : R →+* V)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun z => φ.commutes z)

/-- Apply Spec and return to the original pullbacks. -/
def toScheme : OverIso A B C :=
  ⟨P₂ ≪≫ Scheme.Spec.mapIso φ.toRingEquiv.toCommRingCatIso.op ≪≫ (P₁).symm, by
    change ((P₂).hom ≫ Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫
      (P₁).inv) ≫ pullback.fst _ _ = _
    rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, over_eq,
      pullbackSpecIso_hom_fst]
    rfl⟩

theorem toScheme_hom :
    (toScheme A B C φ).val.hom = (P₂).hom ≫
      Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫ (P₁).inv := rfl

theorem toScheme_toAlgebra : toScheme A B C (toAlgebra A B C e) = e := by
  apply Subtype.ext
  apply Iso.ext
  rw [toScheme_hom, toAlgebra_hom, Spec.map_preimage]
  simp only [affine, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem toAlgebra_toScheme : toAlgebra A B C (toScheme A B C φ) = φ := by
  have h : (affine A B C (toScheme A B C φ)).hom =
      Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) := by
    simp only [affine, Iso.trans_hom, Iso.symm_hom, toScheme_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have eq := toAlgebra_hom A B C (toScheme A B C φ)
  rw [h, Spec.preimage_map] at eq
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) x

/-- No flatness or cocycle hypothesis is needed for this correspondence. -/
def overlapEquiv : OverIso A B C ≃ (U ≃ₐ[L] V) where
  toFun := toAlgebra A B C
  invFun := toScheme A B C
  left_inv := toScheme_toAlgebra A B C
  right_inv := toAlgebra_toScheme A B C

section Coaction
variable [Algebra A C] [IsScalarTower A B C] (D : GLCAmitsurAlgebra.Datum A B C)

/-- The supplied coaction's scheme transition recovers its algebra transition. -/
theorem toAlgebra_specTransition :
    toAlgebra A B C ⟨specTransition A B C D, specTransition_fst A B C D⟩ =
      transition A B C D :=
  toAlgebra_toScheme A B C (transition A B C D)
end Coaction

/-- The two diagonal sections have the same overlap component and identity
coordinate component. They are defined independently of any transition. -/
def sectionFirst : Spec (CommRingCat.of C) ⟶ pullback (first A B) p :=
  pullback.lift (p ≫ diagonal A B) (𝟙 _) (by
    rw [Category.assoc, ← overlapIso_inv_fst, ← Category.assoc (diagonal A B),
      ← diagonal_compare, pullback.diagonal_fst, Category.comp_id, Category.id_comp])

def sectionSecond : Spec (CommRingCat.of C) ⟶ pullback (second A B) p :=
  pullback.lift (p ≫ diagonal A B) (𝟙 _) (by
    rw [Category.assoc, ← overlapIso_inv_snd, ← Category.assoc (diagonal A B),
      ← diagonal_compare, pullback.diagonal_snd, Category.comp_id, Category.id_comp])

local notation "σ" => sectionSecond A B C
local notation "g" => (σ ≫ Iso.hom P₂)
local notation "δ" => Spec.preimage g

private theorem eval_left (b : B) :
    (δ).hom ((show R from b ⊗ₜ[A] (1 : B)) ⊗ₜ[B] (1 : C)) = algebraMap B C b := by
  have h : g ≫ Spec.map (CommRingCat.ofHom (includeLeftRingHom : R →+* V)) ≫
      first A B = p := by
    rw [Category.assoc, ← Category.assoc (P₂).hom, pullbackSpecIso_hom_fst]
    change σ ≫ pullback.fst (second A B) p ≫ first A B = _
    rw [← Category.assoc, sectionSecond, pullback.lift_fst, Category.assoc,
      ← overlapIso_inv_fst, ← Category.assoc (diagonal A B), ← diagonal_compare,
      pullback.diagonal_fst, Category.comp_id]
  have k := congrArg Spec.preimage h
  rw [Spec.preimage_comp, Spec.preimage_comp, first, Spec.preimage_map,
    Spec.preimage_map, Spec.preimage_map] at k
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom k) b

private theorem eval_right (c : C) : (δ).hom ((1 : R) ⊗ₜ[B] c) = c := by
  have h : g ≫ Spec.map (CommRingCat.ofHom (includeRight : C →ₐ[B] V).toRingHom) =
      𝟙 _ := by
    rw [Category.assoc]
    refine Eq.trans (congrArg (fun m => σ ≫ m) (pullbackSpecIso_hom_snd B R C)) ?_
    change σ ≫ pullback.snd (second A B) p = _
    rw [sectionSecond, pullback.lift_snd]
  have k := congrArg Spec.preimage h
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at k
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom k) c

variable [Algebra A C] [IsScalarTower A B C]
local notation "μ" => GLCAmitsurCoaction.counit A B C
local notation "F" => coordinates A B C (toAlgebra A B C e)

/-- The second diagonal section evaluates the right tensor coordinates by
the counit, on every tensor. -/
theorem eval_insert (x : B ⊗[A] C) :
    (δ).hom (rightInsert A B C x) = μ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    rw [rightInsert_tmul, GLCAmitsurCoaction.counit_tmul, Algebra.smul_def]
    conv_rhs => rw [← eval_left A B C b, ← eval_right A B C c, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- In coordinates the restriction of the scheme transition along the
diagonal sends c to the counit of the transition on 1 ⊗ c. -/
theorem diagonal_apply (c : C) :
    (Spec.preimage (σ ≫ e.val.hom ≫ pullback.snd (first A B) p)).hom c =
      μ (F ((1 : B) ⊗ₜ[A] c)) := by
  have h : σ ≫ e.val.hom ≫ pullback.snd (first A B) p =
      g ≫ (affine A B C e).hom ≫
        Spec.map (CommRingCat.ofHom (includeRight : C →ₐ[B] U).toRingHom) := by
    simp only [affine, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg (fun m => σ ≫ e.val.hom ≫ m) (pullbackSpecIso_hom_snd B L C).symm
  rw [h, Spec.preimage_comp, Spec.preimage_comp (affine A B C e).hom _,
    Spec.preimage_map, ← toAlgebra_hom,
    ← eval_insert, coordinates_tmul, rightInsert_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The equality of the two geometric sections is equivalent to the
diagonal law in the tensor presentation of the algebra converse. -/
theorem diagonal_iff :
    σ ≫ e.val.hom = sectionFirst A B C ↔
      ∀ x : B ⊗[A] C, μ (F x) = μ x := by
  constructor
  · intro he
    have unit (c : C) : μ (F ((1 : B) ⊗ₜ[A] c)) = c := by
      rw [← diagonal_apply, ← Category.assoc, he, sectionFirst, pullback.lift_snd,
        Spec.preimage_id]
      rfl
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b c =>
      have hb : (b ⊗ₜ[A] c : B ⊗[A] C) = b • ((1 : B) ⊗ₜ[A] c) := by
        change b ⊗ₜ[A] c = (b * 1) ⊗ₜ[A] c
        rw [mul_one]
      rw [GLCAmitsurCoaction.counit_tmul, hb, coordinates_left,
        GLCAmitsurTriple.counit_rightScalar, unit]
  · intro hx
    apply pullback.hom_ext
    · rw [Category.assoc, e.property, sectionFirst, sectionSecond, pullback.lift_fst,
        pullback.lift_fst]
    · rw [Category.assoc, sectionFirst, pullback.lift_snd]
      apply (@Spec.homEquiv (CommRingCat.of C) (CommRingCat.of C)).injective
      change Spec.preimage _ = Spec.preimage (𝟙 _)
      rw [Spec.preimage_id]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (diagonal_apply A B C e c).trans ((hx _).trans
        ((GLCAmitsurCoaction.counit_tmul A B C 1 c).trans (one_smul B c)))

end
end GLCAffineSpecRecognition
