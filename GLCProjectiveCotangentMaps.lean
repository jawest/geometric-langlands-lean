import GLCProjectiveCotangentTensor
import GLCAffineCartierTensorArrow

/-! An additive intertwining square determines the map on tensor targets uniquely. This gives the intrinsic horizontal comparison for the already checked cubic gauges. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "B" => LaurentPolynomial (Base k)
local notation "Z" => space (Base k)
local notation "F₀" => glued (form (1 : Bˣ))

open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
open Cohomology
variable {k}
open GLCAffineCartier.Signed (onSecond)
variable {M N P Q : (space (Base k)).Modules} {d : underlying M ⟶ underlying N}
  {d' : underlying P ⟶ underlying Q}

theorem tensor_square {β : Bilinear F₀ M N} {C : Bilinear F₀ P Q}
    (h : Law (signedD k) d β) (j : Law (signedD k) d' C)
    (a : M ⟶ P) (c : N ⟶ Q) (sq : d ≫ Effective.forgetMap c = Effective.forgetMap a ≫ d') :
    ∀ U w m, c.val.app (op U) (β.app U w m) = C.app U w (a.val.app (op U) m) := by
  have local_eq (W : (Z).Opens) (r : Γ(Z,W)) (x : Sec M W) :
      c.val.app (op W) (β.app W ((signedD k).app W r) x) =
        C.app W ((signedD k).app W r) (a.val.app (op W) x) := by
    have he (y : Sec M W) : c.val.app (op W) (act d W y) = act d' W (a.val.app (op W) y) :=
      congrArg (fun f : underlying M ⟶ underlying Q => f.val.app (op W) y) sq
    have ht := he (r • x)
    rw [h W r x, map_add, map_smul, he, map_smul, j W r _] at ht
    exact add_right_cancel ht
  intro U w m
  apply (atlas k).detect (N := Q) (U := U)
  intro W i hv
  rw [← PresheafOfModules.naturality_apply, β.res, C.res, ← PresheafOfModules.naturality_apply]
  obtain ⟨s,r,hr⟩ := generator (signedD k) (signed_free k) W hv ((F₀).val.map i.op w)
  rw [← hr, map_smul, LinearMap.smul_apply, map_smul, local_eq, map_smul, LinearMap.smul_apply]

theorem tensor_unique {β : Bilinear F₀ M N} {C : Bilinear F₀ P Q}
    (hb : IsTensor β) (h : Law (signedD k) d β) (j : Law (signedD k) d' C)
    (a : M ⟶ P) (c : N ⟶ Q) (sq : d ≫ Effective.forgetMap c = Effective.forgetMap a ≫ d') :
    c = (hb Q (onSecond C a)).exists.choose :=
  (hb Q (onSecond C a)).unique (tensor_square h j a c sq) (hb Q (onSecond C a)).exists.choose_spec

variable {x y : (LaurentPolynomial (Base k))ˣ} {w v : (Base k)[X] × (Base k)[X]}
    (h : NilGauge.Compatible x w) (g : NilGauge.Compatible y v)

def pairing : Bilinear F₀ (glued (line x)) (glued (form x)) :=
  (signed_connection h).choose

def tensorMap (f : glued (line x) ⟶ glued (line y)) : glued (form x) ⟶ glued (form y) :=
  ((signed_connection h).choose_spec.1 _ (onSecond (pairing g) f)).exists.choose

theorem horizontal_iff (f : glued (line x) ≅ glued (line y))
    (q : glued (form x) ≅ glued (form y)) :
    Cubic.Horizontal k h g f q ↔
      q.hom = tensorMap h g f.hom ∧
      nabla k h ≫ Effective.forgetMap (tensorMap h g f.hom) =
        Effective.forgetMap f.hom ≫ nabla k g := by
  constructor
  · intro sq
    have e : q.hom = tensorMap h g f.hom :=
      tensor_unique (signed_connection h).choose_spec.1 (signed_connection h).choose_spec.2
        (signed_connection g).choose_spec.2 f.hom q.hom sq
    exact ⟨e, by rw [← e]; exact sq⟩
  · rintro ⟨e,sq⟩
    unfold Cubic.Horizontal
    rwa [e]

end
end GLC1.ProjectiveLine.Cotangent
