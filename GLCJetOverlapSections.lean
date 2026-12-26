import GLCJetFrameNatural

/-! Detect the overlap connection equation on images of sections of the original module. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Overlap
open ChartComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 200000

variable (k R A S : Type) [CommRing k] [CommRing R] [CommRing A] [CommRing S]
variable {m : Type} [Fintype m] [DecidableEq m]
variable {M : Type} [AddCommGroup M] [Module R M]
variable [Algebra R A] [Algebra A S]
variable (e : (A ⊗[R] M) ≃ₗ[A] (m → A))

def coords (x : M) : m → S := fun i => algebraMap A S (e (1 ⊗ₜ[R] x) i)

theorem on_coords (P : (m → S) → Prop) (h0 : P 0)
    (hadd : ∀ v w, P v → P w → P (v+w)) (hsmul : ∀ a : S, ∀ v, P v → P (a • v))
    (hx : ∀ x, P (coords R A S e x)) (v : m → S) : P v := by
  have h (t : A ⊗[R] M) : P (fun i => algebraMap A S (e t i)) := by
    induction t using TensorProduct.induction_on with
    | zero => simpa using h0
    | add x y ha hb =>
      rw [map_add]
      simp only [Pi.add_apply,map_add]
      exact hadd _ _ ha hb
    | tmul a x =>
      have ha : a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [ha,map_smul]
      simp only [Pi.smul_apply,smul_eq_mul,map_mul]
      exact hsmul (algebraMap A S a) _ (hx x)
  have hs (j : m) : P (Pi.single j 1) := by
    have z := h (e.symm (Pi.single j 1))
    rw [e.apply_symm_apply] at z
    convert z using 1
    funext i
    by_cases hi : i = j <;> simp [Pi.single_apply,hi]
  have hv : (∑ j, v j • (Pi.single j 1 : m → S)) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hv]
  generalize (Finset.univ : Finset m) = s
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi ih => rw [Finset.sum_insert hi];exact hadd _ _ (hsmul _ _ (hs i)) ih

variable [Algebra k S]
variable (U : Matrix m m (Ω[S⁄k]))

def op (v : m → S) (i : m) : Ω[S⁄k] := D k S (v i) + ∑ j, v j • U i j

omit [DecidableEq m] in
theorem op_add (v w : m → S) (i : m) :
    op k S U (v+w) i = op k S U v i + op k S U w i := by
  simp only [op,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib];abel

omit [DecidableEq m] in
theorem op_smul (a : S) (v : m → S) (i : m) :
    op k S U (a • v) i = a • op k S U v i + v i • D k S a := by
  simp only [op,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,mul_smul,smul_add,Finset.smul_sum]
  abel

theorem test_generators (V : Matrix m m (Ω[S⁄k])) (H : Matrix m m S)
    (h : ∀ x i, op k S V (H.mulVecLin (coords R A S e x)) i =
      ∑ j, H i j • op k S U (coords R A S e x) j) (i j : m) :
    GraphShear.errorForm k S U V H i j = 0 := by
  let P := fun v : m → S => op k S V (H.mulVecLin v) i = ∑ b, H i b • op k S U v b
  have all : ∀ v, P v := by
    apply on_coords R A S e P
    · simp [P,op]
    · intro v w hv hw
      unfold P at *
      simp only [map_add,op_add,hv,hw,smul_add,Finset.sum_add_distrib]
    · intro a v hv
      unfold P at *
      rw [map_smul,op_smul,hv]
      simp only [op_smul,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _
      · simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_smul,mul_smul]
    · exact fun x => h x i
  have a := all (Pi.single j 1)
  unfold P at a
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at a
  have read (b : m) : op k S U (Pi.single j 1) b = U b j := by
    by_cases hb : b = j <;> simp [op,Pi.single_apply,hb]
  simp only [read] at a
  exact sub_eq_zero.mpr a

end
end GLCJet.Overlap
