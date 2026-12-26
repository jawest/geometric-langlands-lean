import GLCJetOverlapMaps

/-! Restriction preserves the ordered cocycle, normalization and first Kähler coefficient. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Overlap
open ChartComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 200000

variable {m : Type} [Fintype m] [DecidableEq m]
variable (k A S : Type) [CommRing k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra k S] [Algebra A S] [IsScalarTower k A S]

theorem cocycle {d : ℕ} (T : Matrix m m (LocalChart.Jets k A d))
    (h : GraphShear.cocycle k A T) :
    GraphShear.cocycle k S ((pair k A S d).mapMatrix T) := by
  have e (i j : Fin 3) :
      (GraphShear.face k S i j).mapMatrix ((pair k A S d).mapMatrix T) =
      (triple k A S d).mapMatrix ((GraphShear.face k A i j).mapMatrix T) :=
    Matrix.ext fun a b => DFunLike.congr_fun (face k A S d i j) (T a b)
  unfold GraphShear.cocycle at *
  rw [e,e,e]
  let g : Matrix m m (TripleChart.Jets k A d) →+* Matrix m m (TripleChart.Jets k S d) := (triple k A S d).mapMatrix
  have a := congrArg g h
  exact (g.map_mul ((GraphShear.face k A 0 1).mapMatrix T)
    ((GraphShear.face k A 1 2).mapMatrix T)).symm.trans a

theorem truncate {d r : ℕ} (h : r ≤ d) (T : Matrix m m (LocalChart.Jets k A d)) :
    (GraphShear.cut k S h).mapMatrix ((pair k A S d).mapMatrix T) =
      (pair k A S r).mapMatrix ((GraphShear.cut k A h).mapMatrix T) :=
  Matrix.ext fun a b => DFunLike.congr_fun (cut k A S h) (T a b)

variable (E : (m → A) →+ (Ω[A⁄k] ⊗[A] (m → A)))

def pulled := (FrameNatural.forms k A E).map (KaehlerDifferential.map k k A S)

theorem first :
    (pair k A S 1).mapMatrix (firstJet k A E) = GraphShear.first k S (pulled k A S E) := by
  rw [firstJet,map_add,map_one,GraphShear.first]
  congr 1
  exact Matrix.ext fun i j => inc k A S _

variable [Algebra ℚ A]

def restrict (c : Chart k A) (d : ℕ) :=
  (pair k A S d).mapMatrix (via k A E c d)

theorem properties (he : Leibniz k A (m → A) E) (fe : GLCCurveFlat.Flat E he)
    (c : Chart k A) (d : ℕ) :
    GraphShear.cocycle k S (restrict k A S E c d) ∧
    (GraphShear.cut k S (Nat.zero_le d)).mapMatrix (restrict k A S E c d) = 1 ∧
    ∀ h : 1 ≤ d, (GraphShear.cut k S h).mapMatrix (restrict k A S E c d) =
      GraphShear.first k S (pulled k A S E) := by
  obtain ⟨a,b,u⟩ := ChartComparison.properties k A E he fe c d
  refine ⟨cocycle k A S _ a,?_,fun h => ?_⟩
  · rw [restrict,truncate]
    exact (congrArg (pair k A S 0).mapMatrix b).trans (map_one _)
  · rw [restrict,truncate]
    exact (congrArg (pair k A S 1).mapMatrix (u h)).trans (first k A S E)

omit [Algebra ℚ A] in
/-- The given chart ring can itself be localized at any element. -/
theorem principal (a : A) (d : ℕ) :
    pair k A (Localization.Away a) d = (LocalChart.localizationEquiv k A d a).toRingHom.comp
      (LocalChart.onSource k A d a).toRingHom := by
  apply LocalChart.jet_hom_ext k A d
  · intro x
    rw [left,RingHom.comp_apply]
    exact (LocalChart.localizationEquiv_left k A d a x).symm
  · intro x
    rw [right,RingHom.comp_apply]
    exact (LocalChart.localizationEquiv_right k A d a x).symm

end
end GLCJet.Overlap
