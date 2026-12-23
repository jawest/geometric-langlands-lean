import GLCFiniteProjectiveDescent
import GLCCurveProjectiveConnection
import GLCCurveHorizontalGlue
import Mathlib.RingTheory.Flat.Localization

/-!
# From a product-cover coaction to connections on the principal charts

Finite projectivity is descended from one cover algebra. Its projections to
the chart rings give the actual frames for Kähler connection and map gluing.
-/

open TensorProduct KaehlerDifferential GLCCurveModuleGlue GLCCurveConnectionGlue
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (recover recover_tmul)

namespace GLCCurvePrincipalAdapter
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

abbrev Sections {ι : Type u} (R : ι → Type u) := ∀ r, R r

variable {A : Type u} [CommRing A] {s : Set A} [Finite s]
  (R : s → Type u) [∀ r, CommRing (R r)] [∀ r, Algebra A (R r)]
  [∀ r : s, IsLocalization (.powers r.val) (R r)]

theorem product_flat : Module.Flat A (Sections R) := by
  classical
  letI := Fintype.ofFinite s
  letI : ∀ r : s, Module.Flat A (R r) := fun r => IsLocalization.flat (R r) (.powers r.val)
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A s R).symm

attribute [local instance] product_flat

theorem product_faithful (hs : Ideal.span s = ⊤) : Module.FaithfullyFlat A (Sections R) := by
  refine (Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality A (Sections R)).mpr
    ⟨product_flat R, ?_⟩
  intro N _ _ hN
  constructor
  intro x y
  apply Module.eq_of_isLocalized_span s hs (fun r => R r ⊗[A] N)
    (fun r => TensorProduct.mk A (R r) N 1)
  intro r
  have h : (1 : Sections R) ⊗ₜ[A] x = (1 : Sections R) ⊗ₜ[A] y := hN.elim _ _
  exact congrArg ((Pi.evalAlgHom A R r).toLinearMap.rTensor N) h

/-- The product-to-chart map is evaluation, with the old A-algebra structure. -/
scoped instance chartAlgebra (r : s) : Algebra (Sections R) (R r) := (Pi.evalRingHom R r).toAlgebra
scoped instance chartTower (r : s) : IsScalarTower A (Sections R) (R r) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {P : Type v} [AddCommGroup P] [Module A P] [Module (Sections R) P]
  [IsScalarTower A (Sections R) P] (D : Datum A (Sections R) P)

local notation "I" => invariants A (Sections R) P D

def frame (r : s) : (R r ⊗[A] I) ≃ₗ[R r] (R r ⊗[Sections R] P) :=
  (AlgebraTensorModule.cancelBaseChange A (Sections R) (R r) (R r) I).symm.trans
    (AlgebraTensorModule.congr (LinearEquiv.refl (R r) (R r)) (recover A (Sections R) P D))

theorem frame_tmul (r : s) (b : R r) (m : I) :
    frame R D r (b ⊗ₜ[A] m) = b ⊗ₜ[Sections R] m.val := by
  rw [frame, LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul,
    AlgebraTensorModule.congr_tmul, recover_tmul, one_smul, LinearEquiv.refl_apply]

variable {k : Type u} [CommRing k] [Algebra k A]
    [∀ r, Algebra k (R r)] [∀ r, IsScalarTower k A (R r)]

abbrev LocalOp (k : Type u) [CommRing k] [∀ r, Algebra k (R r)]
    (P : Type v) [AddCommGroup P] [Module (Sections R) P] :=
  ∀ r : s, (R r ⊗[Sections R] P) →+ (Ω[R r⁄k] ⊗[R r] (R r ⊗[Sections R] P))

variable (F : LocalOp R k P)

def Compatible : Prop :=
  ∀ m : I, Matches (fun r : s => forms k A I (R r))
    (fun r => onGenerators k A I (R r) (reframe k A I (R r) (frame R D r) (F r)) m)

def Glues (C : I →+ (Ω[A⁄k] ⊗[A] I)) : Prop :=
  Leibniz k A I C ∧ ∀ r, Restricts C (frame R D r) (F r)

theorem effective (hs : Ideal.span s = ⊤) [Module.Finite (Sections R) P]
    [Module.Projective (Sections R) P]
    (hF : ∀ r, Leibniz k (R r) _ (F r)) (h : Compatible R D F) :
    ∃! C, Glues R D F C := by
  letI := product_faithful R hs
  obtain ⟨hfin,hproj⟩ := GLCFiniteDescent.finite_projective_invariants A (Sections R) P D
    inferInstance inferInstance
  obtain ⟨C,⟨hc,hpure⟩,_⟩ := effective_projective R hs (frame R D) F hF h
  have hres := fun r => restricts_of_pure C (frame R D r) (F r) (hpure r)
  refine ⟨C, ⟨hc,hres⟩, ?_⟩
  intro E he
  apply AddMonoidHom.ext
  intro m
  apply Module.eq_of_isLocalized_span s hs _ (fun r => forms k A I (R r))
  intro r
  exact (he.2 r m).symm.trans (hres r m)

variable {Q : Type w} [AddCommGroup Q] [Module A Q] [Module (Sections R) Q]
  [IsScalarTower A (Sections R) Q] (E : Datum A (Sections R) Q)
  (J : LocalOp R k Q)

/-- Both downstairs modules and the chart isomorphisms are obtained from
the coactions. Connection compatibility and linear matching are tested
in those frames on the double localizations. -/
theorem effective_arrow (hs : Ideal.span s = ⊤)
    [Module.Finite (Sections R) P] [Module.Projective (Sections R) P]
    [Module.Finite (Sections R) Q] [Module.Projective (Sections R) Q]
    (hF : ∀ r, Leibniz k (R r) _ (F r)) (hJ : ∀ r, Leibniz k (R r) _ (J r))
    (hf : Compatible R D F) (hj : Compatible R E J)
    (g : ∀ r, (R r ⊗[Sections R] P) →ₗ[R r] (R r ⊗[Sections R] Q)) :
    ∃ C H, Glues R D F C ∧ Glues R E J H ∧
      ((MatchingMaps R (frame R D) (frame R E) g ∧ ∀ r, Horizontal (F r) (J r) (g r)) ↔
      ∃! f, Horizontal C H f ∧ ∀ r, Agrees f (frame R D r) (frame R E r) (g r)) := by
  obtain ⟨C,hc,_⟩ := effective R D F hs hF hf
  obtain ⟨H,hh,_⟩ := effective R E J hs hJ hj
  exact ⟨C,H,hc,hh,effective_horizontal C H R (frame R D) (frame R E) g F J
    hc.2 hh.2 hF hJ hs⟩

end
end GLCCurvePrincipalAdapter
