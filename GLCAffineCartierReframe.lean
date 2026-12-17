import GLCAffineCartierSheaf

/-!
# A Laurent-linear isomorphism in the inverted frame gives matching data

The common ring uses X. An infinity-chart section has Laurent coefficients
in Y, so the common scalar b acts there by b(Y⁻¹). A linear isomorphism
out of this module gives the backward transition and its inverse gives
the forward transition.
-/

open CategoryTheory Polynomial GLCAffineOperator ModuleCat
namespace GLCAffineCartier.Recovery
open TwoChart Punctured Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

variable {k : Type u} [Field k] (C D : Chart (baseOpen k))
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "σ" => inversion k

def inverted : ModuleCat.{u} B := (restrictScalars (inversion k)).obj (laurentModule D)

theorem inverted_smul (a : k[X]) (x : D.overlap.obj) :
    a • x = σ (j a) • (show inverted D from x) := by
  change a • x = act D.overlap.property (σ (σ (j a))) x
  rw [inversion_involutive, act_polynomial]

variable (e : (inverted D) ≃ₗ[AwayX k] (laurentModule C))

def backward (e : (inverted D) ≃ₗ[AwayX k] (laurentModule C)) : Change D.overlap C.overlap where
  hom := e.toAddEquiv.toAddMonoidHom
  scalar a x := (congrArg e (inverted_smul D a x)).trans (e.map_smul _ _)

def forward (e : (inverted D) ≃ₗ[AwayX k] (laurentModule C)) : Change C.overlap D.overlap where
  hom := e.symm.toAddEquiv.toAddMonoidHom
  scalar a x := by
    have h : a • x = j a • (show laurentModule C from x) :=
      (act_polynomial C.overlap.property a x).symm
    exact (congrArg e.symm h).trans (e.symm.map_smul _ _)

def pair (e : (inverted D) ≃ₗ[AwayX k] (laurentModule C)) : Modules k where
  zero := C
  infinity := D
  forward := forward C D e
  backward := backward C D e
  left := e.apply_symm_apply
  right := e.symm_apply_apply

theorem reverse_pair (x : D.overlap.obj) :
    reverseChange (pair C D e) x = e x := rfl

end
end GLCAffineCartier.Recovery
