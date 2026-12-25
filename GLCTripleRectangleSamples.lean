import GLCTriplePolynomialEvaluation
import GLCJetTaylorBoxIdeal

open Algebra TensorProduct MvPolynomial TrivSqZeroExt
open GLCJet.TaylorSquare
namespace GLCJet.TripleCoordinates.Rectangle
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400
variable (k : Type u) [CommRing k] (σ : Type v) [DecidableEq σ]
abbrev A₀ := GLCJet.TripleCoordinates.A k σ
abbrev B := Box (A₀ k σ)

omit [DecidableEq σ] in
theorem stepX_nil : Xstep (A₀ k σ) ∈ nilIdeal k (A₀ k σ) := rfl
omit [DecidableEq σ] in
theorem stepY_nil : Ystep (A₀ k σ) ∈ nilIdeal k (A₀ k σ) := rfl

def assign (i j : σ) (a b : B k σ) : σ ⊕ σ → B k σ :=
  Sum.elim (fun l => if l=i then a else 0) (fun l => if l=j then b else 0)

theorem assign_nil (i j : σ) (a b : B k σ)
    (ha : a ∈ nilIdeal k (A₀ k σ)) (hb : b ∈ nilIdeal k (A₀ k σ)) :
    ∀ l, assign k σ i j a b l ∈ nilIdeal k (A₀ k σ) := by
  intro l; cases l <;> simp only [assign,Sum.elim_inl,Sum.elim_inr] <;>
    split <;> first | exact ha | exact hb | exact zero_mem _

def rectSample (i j : σ) (a b : B k σ)
    (ha : a ∈ nilIdeal k (A₀ k σ)) (hb : b ∈ nilIdeal k (A₀ k σ)) :
    TJ k σ 2 →+* B k σ :=
  evalActual k σ (origin k σ).toRingHom (assign k σ i j a b) 2 _
    (assign_nil k σ i j a b ha hb) (nil_cube k (A₀ k σ))

def forward (i j : σ) : TJ k σ 2 →+* B k σ :=
  rectSample k σ i j (Xstep _) (Ystep _) (stepX_nil k σ) (stepY_nil k σ)
def reverse (i j : σ) : TJ k σ 2 →+* B k σ :=
  rectSample k σ j i (Ystep _) (Xstep _) (stepY_nil k σ) (stepX_nil k σ)

theorem forward01 (i j : σ) :
    forward k σ i j (Ideal.Quotient.mk _ (step01 k σ i)) = Xstep (A₀ k σ) := by
  unfold forward rectSample
  rw [evalActual_step01]
  simp [assign]

theorem forward12 (i j : σ) :
    forward k σ i j (Ideal.Quotient.mk _ (step12 k σ j)) = Ystep (A₀ k σ) := by
  unfold forward rectSample
  rw [evalActual_step12]
  simp [assign]

theorem reverse01 (i j : σ) :
    reverse k σ i j (Ideal.Quotient.mk _ (step01 k σ j)) = Ystep (A₀ k σ) := by
  unfold reverse rectSample
  rw [evalActual_step01]
  simp [assign]

theorem reverse12 (i j : σ) :
    reverse k σ i j (Ideal.Quotient.mk _ (step12 k σ i)) = Xstep (A₀ k σ) := by
  unfold reverse rectSample
  rw [evalActual_step12]
  simp [assign]

theorem forward_source (i j : σ) (a : A₀ k σ) :
    forward k σ i j (Ideal.Quotient.mk _ (p0 k σ a)) = origin k σ a := by
  unfold forward rectSample
  exact evalActual_point0 k σ _ _ 2 _ _ _ a

theorem reverse_source (i j : σ) (a : A₀ k σ) :
    reverse k σ i j (Ideal.Quotient.mk _ (p0 k σ a)) = origin k σ a := by
  unfold reverse rectSample
  exact evalActual_point0 k σ _ _ 2 _ _ _ a

theorem forward_target_X (i j l : σ) :
    forward k σ i j (Ideal.Quotient.mk _ (p2 k σ (X l))) =
      origin k σ (X l) + (if l=i then Xstep _ else 0) + (if l=j then Ystep _ else 0) := by
  unfold forward rectSample
  rw [evalActual_point2X]
  rfl

theorem reverse_target_X (i j l : σ) :
    reverse k σ i j (Ideal.Quotient.mk _ (p2 k σ (X l))) =
      origin k σ (X l) + (if l=j then Ystep _ else 0) + (if l=i then Xstep _ else 0) := by
  unfold reverse rectSample
  rw [evalActual_point2X]
  rfl

theorem forward_reverse_same_end_X (i j l : σ) :
    forward k σ i j (Ideal.Quotient.mk _ (p2 k σ (X l))) =
      reverse k σ i j (Ideal.Quotient.mk _ (p2 k σ (X l))) := by
  rw [forward_target_X,reverse_target_X]
  abel

end
end GLCJet.TripleCoordinates.Rectangle
