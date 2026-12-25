import GLCJetGaugeTransport
open Matrix.GeneralLinearGroup
namespace GLCJet.GaugeTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
universe u v w z
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ)
variable {m : Type w} [DecidableEq m] [Fintype m]
variable {R : Type z} [CommRing R]
variable (eval : TripleChart.Jets k A n →+* R)
variable (i j : Fin 3)

def pointRing : A →+* TripleChart.Jets k A n :=
  ((TripleChart.q k A n).comp (TripleChart.pointAt k A i)).toRingHom

theorem evaluate_at (G : Matrix.GeneralLinearGroup m A) :
    map eval (atPoint k A n i G) = map (eval.comp (pointRing k A n i)) G := rfl

theorem evaluate_along (G : Matrix.GeneralLinearGroup m A) :
    map eval (along k A n i j G) =
      (map (eval.comp (pointRing k A n i)) G)⁻¹ *
        map (eval.comp (pointRing k A n j)) G := by
  rw [along_formula, map_mul, map_inv, evaluate_at, evaluate_at]

end
end GLCJet.GaugeTransport
