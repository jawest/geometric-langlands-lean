import GLCJetChartIndependent
import GLCJetGraphTransport

/-! From intrinsic horizontal maps to endpoint naturality of the finite transports.
The source and target can use different formally étale charts. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.FrameNatural
open ChartComparison EtalePolynomialFaces
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 210000

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
local notation "W" => Ω[B⁄k]
variable (C : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B)))
variable (E : (n → B) →+ (Ω[B⁄k] ⊗[B] (n → B)))

def forms : Matrix m m W := Matrix.of fun i j => entry k B i (C (Pi.single j 1))

theorem read (hc : Leibniz k B (m → B) C) (v : m → B) (i : m) :
    entry k B i (C v) = D k B (v i) + ∑ j, v j • forms k B C i j := by
  have hv : (∑ j, v j • (Pi.single j 1 : m → B)) = v := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← hv,map_sum,map_sum]
  simp only [hc _ _,map_add,map_smul,entry_pure,Finset.sum_add_distrib]
  rw [add_comm]
  simp [Pi.single_apply,forms]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem read_map (H : Matrix n m B) (t : W ⊗[B] (m → B)) (i : n) :
    entry k B i (H.mulVecLin.lTensor W t) = ∑ j, H i j • entry k B j t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]; simp [map_add,smul_add,Finset.sum_add_distrib]
  | tmul ω v =>
    simp only [LinearMap.lTensor_tmul,entry_pure,Matrix.mulVecLin_apply,Matrix.mulVec,
      dotProduct,Finset.sum_smul,mul_smul]

theorem horizontal_error (he : Leibniz k B (n → B) E)
    (H : Matrix n m B) (h : Horizontal C E H.mulVecLin) (i : n) (j : m) :
    GraphShear.errorForm k B (forms k B C) (forms k B E) H i j = 0 := by
  have a := congrArg (entry k B i) (h (Pi.single j 1))
  rw [read k B E he,read_map,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at a
  exact sub_eq_zero.mpr a

variable [Algebra ℚ B]

theorem zero_order (hc : Leibniz k B (m → B) C) (fc : GLCCurveFlat.Flat C hc)
    (c : Chart k B) : via k B C c 0 = 1 := by
  have b := (properties k B C hc fc c 0).2.1
  have e : ∀ M : Matrix m m (actualPair k B 0),
      (actualPairRestrict k B (Nat.zero_le 0)).mapMatrix M = M := by
    intro M
    ext a b
    change actualPairRestrict k B (Nat.zero_le 0) (M a b) = M a b
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (M a b)
    rw [← hw]
    rfl
  exact (e _).symm.trans b

theorem natural (hc : Leibniz k B (m → B) C) (he : Leibniz k B (n → B) E)
    (fc : GLCCurveFlat.Flat C hc) (fe : GLCCurveFlat.Flat E he)
    (H : Matrix n m B) (h : Horizontal C E H.mulVecLin)
    (c c' : Chart k B) (d : ℕ) :
    via k B E c' d * H.map (LocalChart.right k B d) =
      H.map (LocalChart.left k B d) * via k B C c d := by
  cases d with
  | zero =>
    rw [zero_order k B E he fe,zero_order k B C hc fc,Matrix.one_mul,Matrix.mul_one]
    apply Matrix.ext
    intro i j
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [Nat.zero_add,pow_one]
    exact one_smul_sub_smul_one_mem_ideal k (H i j)
  | succ d =>
    letI := c.alg
    letI := c.tower
    letI := c.etale
    have hd : 1 ≤ d+1 := Nat.succ_le_succ (Nat.zero_le d)
    obtain ⟨a,b,u⟩ := properties k B C hc fc c (d+1)
    obtain ⟨a',b',u'⟩ := properties k B E he fe c' (d+1)
    exact GraphShear.natural_of_unique k B hd
      (actual_etale_cocycle_first_jet_unique k (Fin 2) B _ hd)
      _ _ a a' b b' (forms k B C) (forms k B E) (u hd) (u' hd)
      H (horizontal_error k B C E he H h)

end
end GLCJet.FrameNatural
