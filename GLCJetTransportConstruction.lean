import GLCPolynomialJetTruncation
import GLCJetCovariantDivided

open Finset Function
namespace GLCJet.OrdinaryTransport
open GLCJet.DividedPower
open GLCJet.FramedCurvature.Framed (Mat Vec)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

abbrev B := PolyCoordinates.P ℚ (Fin 2)
abbrev Differences := PolyCoordinates.Differ ℚ (Fin 2)
abbrev DI := PolyCoordinates.J ℚ (Fin 2)
abbrev Jet (n : ℕ) := PolyCoordinates.Pair ℚ (Fin 2) ⧸ PolyCoordinates.I ℚ (Fin 2)^(n+1)
abbrev CoordJet (n : ℕ) := Differences ⧸ DI^(n+1)

variable {m : Type} [Fintype m]

def coefficient (U V : Mat m) (ij : ℕ × ℕ) (z : Vec m) : Vec m :=
  covariant 0 U ij.1 (covariant 1 V ij.2 z)

def term (U V : Mat m) (ij : ℕ × ℕ) (z : Vec m) (j : m) : Differences :=
  MvPolynomial.C (coefficient U V ij z j) *
    (MvPolynomial.X 0 ^ ij.1 * MvPolynomial.X 1 ^ ij.2)

def layer (U V : Mat m) (d : ℕ) (z : Vec m) (j : m) : Differences :=
  ∑ ij ∈ antidiagonal d, term U V ij z j

def series (U V : Mat m) (n : ℕ) (z : Vec m) (j : m) : Differences :=
  ∑ d ∈ range (n+1), layer U V d z j

def transport (U V : Mat m) (n : ℕ) (z : Vec m) (j : m) : Jet n :=
  (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n).symm
    (Ideal.Quotient.mk _ (series U V n z j))

theorem transport_coordinate (U V : Mat m) (n : ℕ) (z : Vec m) (j : m) :
    PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n (transport U V n z j) =
      Ideal.Quotient.mk _ (series U V n z j) := by
  exact RingEquiv.apply_symm_apply _ _

theorem term_mem_pow (U V : Mat m) (ij : ℕ × ℕ) (z : Vec m) (j : m) :
    term U V ij z j ∈ DI ^ (ij.1 + ij.2) := by
  have hx (i : Fin 2) : (MvPolynomial.X i : Differences) ∈ DI :=
    Ideal.subset_span (Set.mem_range_self i)
  unfold term
  apply Ideal.mul_mem_left
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx 0) _) (Ideal.pow_mem_pow (hx 1) _)

theorem layer_mem_pow (U V : Mat m) (d : ℕ) (z : Vec m) (j : m) :
    layer U V d z j ∈ DI^d := by
  apply Ideal.sum_mem
  intro ij hij
  rw [← mem_antidiagonal.mp hij]
  exact term_mem_pow U V ij z j

theorem series_zero (U V : Mat m) (z : Vec m) (j : m) :
    series U V 0 z j = MvPolynomial.C (z j) := by
  simp [series, layer, term, coefficient, covariant, Function.iterate_zero]

theorem series_succ (U V : Mat m) (n : ℕ) (z : Vec m) (j : m) :
    series U V (n+1) z j = series U V n z j + layer U V (n+1) z j := by
  exact Finset.sum_range_succ _ _

theorem transport_zero (U V : Mat m) (z : Vec m) (j : m) :
    transport U V 0 z j = Ideal.Quotient.mk _
      (PolyCoordinates.lower ℚ (Fin 2) (z j)) := by
  apply (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 0).injective
  rw [transport_coordinate, series_zero, PolyCoordinates.truncatedCoordinate_left]

end
end GLCJet.OrdinaryTransport
