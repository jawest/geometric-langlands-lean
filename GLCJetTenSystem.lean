import GLCJetTenExtend

/-! Tensoring two actual transport systems at every order. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (E : System k R M) (H : System k R N) (d : ℕ)

def pairIso : JetIso k R (M ⊗[R] N) d :=
  product (right k R d).toRingHom (left k R d).toRingHom (E.iso d) (H.iso d)

theorem normal : Normalized (pairIso E H d) := by
  unfold Normalized pairIso
  rw [extend_product]
  have e := E.normal d
  have h := H.normal d
  unfold Normalized at e h
  rw [e,h,product_refl]

theorem trunc {n : ℕ} (h : n ≤ d) :
    reduceJet (pairIso E H d) h = pairIso E H n := by
  unfold reduceJet pairIso
  rw [extend_product]
  exact congrArg₂ (product _ _) (E.cut h) (H.cut h)

theorem face (i j : Fin 3) :
    Unframe.along (pairIso E H d) i j =
      product (pt k R d j) (pt k R d i) (Unframe.along (E.iso d) i j) (Unframe.along (H.iso d) i j) := by
  unfold Unframe.along pairIso
  rw [extend_product]

theorem law : Cocycle (pairIso E H d) := by
  unfold Cocycle
  rw [face,face,face,product_trans,E.law d,H.law d]

def tensor : System k R (M ⊗[R] N) where
  iso := pairIso E H
  normal := normal E H
  cut := fun {_ n} h => trunc E H n h
  law := law E H

end
end GLCJet.Tower.Ten
