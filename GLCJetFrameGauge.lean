import GLCJetFrameNatural

/-! Active gauge G sends vectors to Gv and connections to (1 ⊗ G) C G⁻¹. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.FrameNatural
open ChartComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1450

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable {m : Type} [Fintype m] [DecidableEq m]
local notation "W" => Ω[B⁄k]
local notation "F" => m → B
variable (C : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B))) (G : (Matrix m m B)ˣ)

def gauge : (m → B) →+ (W ⊗[B] (m → B)) :=
  (G.val.mulVecLin.lTensor W).toAddMonoidHom.comp
    (C.comp G.inv.mulVecLin.toAddMonoidHom)

theorem gauge_apply (z : F) :
    gauge k B C G z = G.val.mulVecLin.lTensor W (C (G.inv.mulVecLin z)) := rfl

theorem gauge_rule (hc : Leibniz k B F C) : Leibniz k B F (gauge k B C G) := by
  intro a z
  rw [gauge_apply,gauge_apply,map_smul,hc,map_add,map_smul,LinearMap.lTensor_tmul]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,G.val_inv,Matrix.one_mulVec]

theorem gauge_horizontal : Horizontal C (gauge k B C G) G.val.mulVecLin := by
  intro z
  rw [gauge_apply]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,G.inv_val,Matrix.one_mulVec]

theorem gauge_flat (hc : Leibniz k B F C) (fc : GLCCurveFlat.Flat C hc) :
    GLCCurveFlat.Flat (gauge k B C G) (gauge_rule k B C G hc) := by
  refine GLCCurveFlat.flat_of_surjective G.val.mulVecLin (gauge_horizontal k B C G) ?_ fc
  intro z
  refine ⟨G.inv.mulVecLin z,?_⟩
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,G.val_inv,Matrix.one_mulVec]

theorem gauge_form (hc : Leibniz k B F C) (i j : m) :
    D k B (G.val i j) + (∑ b, G.val b j • forms k B (gauge k B C G) i b) =
      ∑ a, G.val i a • forms k B C a j :=
  sub_eq_zero.mp (horizontal_error k B C _ (gauge_rule k B C G hc)
    G.val (gauge_horizontal k B C G) i j)

theorem endpoints [Algebra ℚ B] (hc : Leibniz k B F C) (fc : GLCCurveFlat.Flat C hc)
    (c c' : Chart k B) (d : ℕ) :
    via k B (gauge k B C G) c' d =
      G.val.map (LocalChart.left k B d) * via k B C c d * G.inv.map (LocalChart.right k B d) := by
  rw [← natural k B C _ hc (gauge_rule k B C G hc) fc (gauge_flat k B C G hc fc)
    G.val (gauge_horizontal k B C G) c c' d,Matrix.mul_assoc]
  have p : G.val.map (LocalChart.right k B d) * G.inv.map (LocalChart.right k B d) = 1 := by
    let f := (LocalChart.right k B d).toRingHom
    change f.mapMatrix G.val * f.mapMatrix G.inv = 1
    rw [← map_mul,G.val_inv,map_one]
  rw [p,Matrix.mul_one]

end
end GLCJet.FrameNatural
