import GLCAffineCartierNaturality

/-! Extend a square tested on affine numerators to arbitrary Laurent
sections. The infinity scalar acts through coordinate inversion. -/

open CategoryTheory Polynomial GLCAffineOperator
namespace GLCAffineCartier.Full
open TwoChart Punctured Geometry Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable {k : Type u} [Field k] {P Q : Modules k}
local notation "j" => algebraMap k[X] (AwayX k)
local notation "T" => moduleTransitions k
local notation "σ" => inversion k

def affineLift {C D : Chart (baseOpen k)} (f : C.affine ⟶ D.affine) : C ⟶ D where
  affine := f
  overlap := C.frame.hom ≫ (baseOpen k).map f ≫ D.frame.inv
  square := by simp

private theorem reverse_smul (P : Modules k) (a : k[X]) (y : P.infinity.overlap.obj) :
    reverseChange P (a • y) = σ (j a) • (show laurentModule P.zero from reverseChange P y) :=
  (show Change P.infinity.overlap P.zero.overlap from P.backward).scalar a y

theorem extend_reverse (u : P.zero ⟶ Q.zero) (v : P.infinity ⟶ Q.infinity)
    (h : ∀ x : P.infinity.affine,
      laurentMap u (reverseChange P (chartValue P.infinity x)) =
        reverseChange Q (chartValue Q.infinity (v.affine x))) (y : P.infinity.overlap.obj) :
    laurentMap u (reverseChange P y) =
      reverseChange Q ((downstairs k).ι.map v.overlap y) := by
  letI := chart_localized P.infinity
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers (X : k[X]))
    (chartValue P.infinity) y
  have e := h x
  change (s : k[X]) • y = _ at hs
  rw [← hs, ← chart_natural v, ← hs, reverse_smul, map_smul,
    show (downstairs k).ι.map v.overlap ((s : k[X]) • y) =
      (s : k[X]) • (downstairs k).ι.map v.overlap y from
        ((downstairs k).ι.map v.overlap).hom.map_smul _ _, reverse_smul] at e
  exact ((IsLocalization.map_units (AwayX k) s).map σ).smul_left_cancel.mp e

theorem forward_square (u : P.zero ⟶ Q.zero) (v : P.infinity ⟶ Q.infinity)
    (h : ∀ x : P.infinity.affine,
      laurentMap u (reverseChange P (chartValue P.infinity x)) =
        reverseChange Q (chartValue Q.infinity (v.affine x))) (x : P.zero.overlap.obj) :
    (T).sections.map v ((T).run P.forward x) = (T).run Q.forward ((T).sections.map u x) := by
  have e : (T).sections.map u ((T).run P.backward ((T).run P.forward x)) =
      (T).run Q.backward ((T).sections.map v ((T).run P.forward x)) :=
    extend_reverse (P := P) (Q := Q) u v h _
  rw [P.left] at e
  rw [e, Q.right]

end
end GLCAffineCartier.Full
