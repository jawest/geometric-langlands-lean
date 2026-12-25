import GLCTripleJetsLocalFaces
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open Algebra TensorProduct Matrix.GeneralLinearGroup GLCJet.SecondDiagonal
namespace GLCJet.GaugeTransport
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ)
variable {m : Type w} [DecidableEq m] [Fintype m]

def gauge (G : Matrix.GeneralLinearGroup m A) : Matrix.GeneralLinearGroup m (LocalChart.Jets k A n) :=
  (map (LocalChart.left k A n).toRingHom G)⁻¹ * map (LocalChart.right k A n).toRingHom G

def atPoint (i : Fin 3) (G : Matrix.GeneralLinearGroup m A) : Matrix.GeneralLinearGroup m (TripleChart.Jets k A n) :=
  map ((TripleChart.q k A n).comp (TripleChart.pointAt k A i)).toRingHom G

def along (i j : Fin 3) (G : Matrix.GeneralLinearGroup m A) : Matrix.GeneralLinearGroup m (TripleChart.Jets k A n) :=
  map (TripleChart.edgeJet k A n i j).toRingHom (gauge k A n G)

theorem along_formula (i j : Fin 3) (G : Matrix.GeneralLinearGroup m A) :
    along k A n i j G = (atPoint k A n i G)⁻¹ * atPoint k A n j G := by
  have h0 : (TripleChart.edgeJet k A n i j).toRingHom.comp (LocalChart.left k A n).toRingHom =
      ((TripleChart.q k A n).comp (TripleChart.pointAt k A i)).toRingHom :=
    RingHom.ext (TripleChart.edgeJet_left k A n i j)
  have h1 : (TripleChart.edgeJet k A n i j).toRingHom.comp (LocalChart.right k A n).toRingHom =
      ((TripleChart.q k A n).comp (TripleChart.pointAt k A j)).toRingHom :=
    RingHom.ext (TripleChart.edgeJet_right k A n i j)
  have l : map (TripleChart.edgeJet k A n i j).toRingHom (map (LocalChart.left k A n).toRingHom G)
      = atPoint k A n i G := by
    change map ((TripleChart.edgeJet k A n i j).toRingHom.comp (LocalChart.left k A n).toRingHom) G = _
    rw [h0]
    rfl
  have r : map (TripleChart.edgeJet k A n i j).toRingHom (map (LocalChart.right k A n).toRingHom G)
      = atPoint k A n j G := by
    change map ((TripleChart.edgeJet k A n i j).toRingHom.comp (LocalChart.right k A n).toRingHom) G = _
    rw [h1]
    rfl
  simp only [along, gauge, map_mul, map_inv, l, r]

/-- On the actual finite total-order triple quotient, a pure gauge
has a genuine cocycle and the orientation is fixed by G(source)⁻¹G(target). -/
theorem cocycle (i j l : Fin 3) (G : Matrix.GeneralLinearGroup m A) :
    along k A n i j G * along k A n j l G = along k A n i l G := by
  simp only [along_formula]
  rw [mul_assoc, ← mul_assoc (atPoint k A n j G), mul_inv_cancel, one_mul]

theorem gauge_invertibles (G : Matrix.GeneralLinearGroup m A) (s : A) :
    map (LocalChart.localizationEquiv k A n s).toRingHom
      (map (LocalChart.onSource k A n s).toRingHom (gauge k A n G)) =
    gauge k (LocalChart.Base A s) n (map (LocalChart.onBase k A s).toRingHom G) := by
  have h0 : (LocalChart.localizationEquiv k A n s).toRingHom.comp
      ((LocalChart.onSource k A n s).toRingHom.comp (LocalChart.left k A n).toRingHom) =
      (LocalChart.left k (LocalChart.Base A s) n).toRingHom.comp (LocalChart.onBase k A s).toRingHom :=
    RingHom.ext (LocalChart.localizationEquiv_left k A n s)
  have h1 : (LocalChart.localizationEquiv k A n s).toRingHom.comp
      ((LocalChart.onSource k A n s).toRingHom.comp (LocalChart.right k A n).toRingHom) =
      (LocalChart.right k (LocalChart.Base A s) n).toRingHom.comp (LocalChart.onBase k A s).toRingHom :=
    RingHom.ext (LocalChart.localizationEquiv_right k A n s)
  have l : map (LocalChart.localizationEquiv k A n s).toRingHom
        (map (LocalChart.onSource k A n s).toRingHom (map (LocalChart.left k A n).toRingHom G))
      = map (LocalChart.left k (LocalChart.Base A s) n).toRingHom
        (map (LocalChart.onBase k A s).toRingHom G) := by
    change map ((LocalChart.localizationEquiv k A n s).toRingHom.comp
      ((LocalChart.onSource k A n s).toRingHom.comp (LocalChart.left k A n).toRingHom)) G =
      map ((LocalChart.left k (LocalChart.Base A s) n).toRingHom.comp
        (LocalChart.onBase k A s).toRingHom) G
    rw [h0]
  have r : map (LocalChart.localizationEquiv k A n s).toRingHom
        (map (LocalChart.onSource k A n s).toRingHom (map (LocalChart.right k A n).toRingHom G))
      = map (LocalChart.right k (LocalChart.Base A s) n).toRingHom
        (map (LocalChart.onBase k A s).toRingHom G) := by
    change map ((LocalChart.localizationEquiv k A n s).toRingHom.comp
      ((LocalChart.onSource k A n s).toRingHom.comp (LocalChart.right k A n).toRingHom)) G =
      map ((LocalChart.right k (LocalChart.Base A s) n).toRingHom.comp
        (LocalChart.onBase k A s).toRingHom) G
    rw [h1]
  simp only [gauge, map_mul, map_inv, l, r]

end
end GLCJet.GaugeTransport
