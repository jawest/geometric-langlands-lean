import GLCAffineSpecEffectivity
import GLCAmitsurAlgebraCategory

/-!
# Compatible morphisms of affine descent data

The square on the two scheme pullbacks detects preservation of the
coaction by the contravariant map on coordinates. This uses no flatness.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineSpecRecognition GLCAffineSpecBraid
open GLCAffineCechAlgebra GLCAffineCechAlgebraConverse GLCAmitsurAlgebra
open GLCAmitsurRoundTrip (Preserves)

namespace GLCAffineSpecDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 500

section Pullback
variable {S T X Y Z : Scheme.{u}} (v : T ⟶ S)
  {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
  (f : X ⟶ Y) (h : f ≫ q = p)

/-- The actual base change of a scheme morphism over S. -/
def changeBase : pullback v p ⟶ pullback v q :=
  pullback.map v p v q (𝟙 _) f (𝟙 _) (by simp) (by rw [Category.comp_id, h])

theorem changeBase_fst :
    changeBase v f h ≫ pullback.fst v q = pullback.fst v p := by
  rw [changeBase, pullback.map, pullback.lift_fst, Category.comp_id]

theorem changeBase_snd :
    changeBase v f h ≫ pullback.snd v q = pullback.snd v p ≫ f := by
  rw [changeBase, pullback.map, pullback.lift_snd]

theorem changeBase_id (p : X ⟶ S) :
    changeBase v (𝟙 X) (Category.id_comp p) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [changeBase_fst, Category.id_comp]
  · rw [changeBase_snd, Category.comp_id, Category.id_comp]

theorem changeBase_comp (g : Y ⟶ Z) (k : g ≫ r = q) :
    changeBase v (f ≫ g) (show (f ≫ g) ≫ r = p by rw [Category.assoc, k, h]) =
      changeBase v f h ≫ changeBase v g k := by
  apply pullback.hom_ext
  · rw [changeBase_fst, Category.assoc, changeBase_fst, changeBase_fst]
  · rw [changeBase_snd, Category.assoc, changeBase_snd, ← Category.assoc (changeBase v f h), changeBase_snd,
      Category.assoc]
end Pullback

variable (A B C D : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra B C] [Algebra B D]
local notation "Sp[" X "]" => Spec (CommRingCat.of X)
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "q" => Spec.map (CommRingCat.ofHom (algebraMap B D))
local notation "s" => second A B
local notation "t" => first A B

/-- A square between the given isomorphisms, from the second pullback to the first. -/
def Compatible (e : OverIso A B C) (e' : OverIso A B D) (f : Sp[C] ⟶ Sp[D])
    (h : f ≫ q = p) : Prop :=
  e.val.hom ≫ changeBase t f h = changeBase s f h ≫ e'.val.hom

variable (φ : D →ₐ[B] C)
local notation "g" => Spec.map (CommRingCat.ofHom φ.toRingHom)

theorem spec_over : g ≫ q = p := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext φ.commutes

/-- Recover the algebra homomorphism in the opposite direction. -/
def onRings (f : Sp[C] ⟶ Sp[D]) (h : f ≫ q = p) : D →ₐ[B] C :=
  { (Spec.preimage f).hom with
    commutes' := by
      have he : CommRingCat.ofHom (algebraMap B D) ≫ Spec.preimage f =
          CommRingCat.ofHom (algebraMap B C) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, h]
      exact fun b => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) b }

theorem spec_onRings (f : Sp[C] ⟶ Sp[D]) (h : f ≫ q = p) :
    Spec.map (CommRingCat.ofHom (onRings B C D f h).toRingHom) = f := Spec.map_preimage f

theorem onRings_spec : onRings B C D g (spec_over B C D φ) = φ := by
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Spec.preimage_map (CommRingCat.ofHom φ.toRingHom))) x

variable [Algebra A C] [Algebra A D] [IsScalarTower A B C] [IsScalarTower A B D]
local notation "M" => Algebra.TensorProduct.map (AlgHom.id A B) (φ.restrictScalars A)
local notation "m" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom M))

theorem second_iso : IsIso (fromSecond A B C) := by
  change IsIso ((pullbackSpecIso B (GLCAffineOverlapModule.RightRing A B) C).hom ≫
    (Scheme.Spec.mapIso (rightCoordinates A B C).symm.toRingEquiv.toCommRingCatIso.op).hom)
  infer_instance

/-- On the second pullback, the free slot is unchanged. -/
theorem second_natural :
    changeBase s g (spec_over B C D φ) ≫ fromSecond A B D = fromSecond A B C ≫ m := by
  apply (pair_pb A B D).hom_ext
  · have hm : m ≫ outer A B D = outer A B C := by
      rw [outer, outer, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      change M (b ⊗ₜ[A] (1 : D)) = b ⊗ₜ[A] (1 : C)
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl
    rw [Category.assoc, second_outer, ← Category.assoc, changeBase_fst,
      Category.assoc, hm, second_outer]
  · have hm : m ≫ inner A B D = inner A B C ≫ g := by
      rw [inner, inner, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
    rw [Category.assoc, second_inner, changeBase_snd, Category.assoc, hm,
      ← Category.assoc, second_inner]

theorem second_rho (d : Datum A B C) :
    (specTransition A B C d).hom ≫ pullback.snd t p =
      fromSecond A B C ≫ Spec.map (CommRingCat.ofHom d.rho.toRingHom) := by
  rw [specTransition_snd, fromSecond, Category.assoc, ← Spec.map_comp]
  rfl

private theorem tensor_apply (x : B ⊗[A] D) :
    M x = AlgebraTensorModule.lTensor B B (φ.toLinearMap.restrictScalars A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable (d : Datum A B C) (d' : Datum A B D)
local notation "e₁" => (Subtype.mk (specTransition A B C d) (specTransition_fst A B C d) : OverIso A B C)
local notation "e₂" => (Subtype.mk (specTransition A B D d') (specTransition_fst A B D d') : OverIso A B D)

/-- Compatibility of actual scheme maps is equivalent to the preservation law
for the opposite B-algebra map. -/
theorem compatible_iff :
    Compatible A B C D e₁ e₂ g (spec_over B C D φ) ↔
      Preserves A B (linearDatum A B D d') (linearDatum A B C d) φ.toLinearMap := by
  letI := second_iso A B C
  let a := (specTransition A B C d).hom ≫ changeBase t g (spec_over B C D φ)
  let b := changeBase s g (spec_over B C D φ) ≫ (specTransition A B D d').hom
  have hf : a ≫ pullback.fst t q = b ≫ pullback.fst t q := by
    dsimp only [a, b]
    rw [Category.assoc, changeBase_fst, specTransition_fst, Category.assoc,
      specTransition_fst, changeBase_fst]
  change a = b ↔ _
  rw [show a = b ↔ a ≫ pullback.snd t q = b ≫ pullback.snd t q from
    ⟨fun h => h ▸ rfl, fun h => pullback.hom_ext hf h⟩]
  dsimp only [a, b]
  rw [Category.assoc, changeBase_snd, ← Category.assoc, second_rho,
    Category.assoc _ (specTransition A B D d').hom, second_rho,
    ← Category.assoc (changeBase s _ _), second_natural, Category.assoc, Category.assoc,
    cancel_epi, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  constructor
  · intro h y
    rw [← tensor_apply]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) y
  · intro h
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    change d.rho (φ y) = M (d'.rho y)
    rw [tensor_apply]
    exact h y

end
end GLCAffineSpecDescent
