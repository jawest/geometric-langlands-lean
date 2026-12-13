import GLC1TorusDescent
import GLCAffineOperator

/-!
# Horizontal split-torus covectors on the affine line

Arinkin–Gaitsgory (arXiv:1201.6343v4), §§11.1.1–11.1.2, use the
Chevalley test at a point for a horizontal coadjoint section. Here we
work in the free split coordinates over k[X] with the trivial connection.
We check the single-point implication in this affine model only.
-/

set_option warningAsError true

open Polynomial

namespace GLC1.Torus.AffineLine

noncomputable section

variable (k : Type*) [Field k] (ι : Type*)

/-- The trivial connection in free coordinates, with one Kähler differential
per coefficient. For a split torus of finite rank these are the dual Lie coordinates. -/
def connection : (ι → k[X]) →ₗ[k] (ι → Ω[k[X]⁄k]) :=
  (KaehlerDifferential.D k k[X]).toLinearMap.compLeft ι

variable {k ι}

theorem connection_apply (s : ι → k[X]) (i : ι) :
    connection k ι s i = KaehlerDifferential.D k k[X] (s i) := rfl

theorem connection_leibniz (f : k[X]) (s : ι → k[X]) :
    connection k ι (f • s) = f • connection k ι s +
      fun i => s i • KaehlerDifferential.D k k[X] f := by
  funext i
  exact (KaehlerDifferential.D k k[X]).leibniz f (s i)

/-- Contraction with the coordinate vector field differentiates each entry. -/
theorem contract_connection (s : ι → k[X]) (i : ι) :
    (derivative' (R := k)).liftKaehlerDifferential (connection k ι s i) = derivative (s i) :=
  Derivation.liftKaehlerDifferential_comp_D derivative' (s i)

open GLCAffineOperator in
/-- The contracted connection agrees on polynomial inputs with the existing
differential operator on the principal open D(X). -/
theorem contract_connection_away (s : ι → k[X]) (i : ι) :
    algebraMap k[X] (AwayX k)
        ((derivative' (R := k)).liftKaehlerDifferential (connection k ι s i)) =
      derivAwayX k (algebraMap k[X] (AwayX k) (s i)) := by
  rw [contract_connection, derivAwayX_apply_polynomial]

theorem connection_constant (c : ι → k) : connection k ι (fun i => C (c i)) = 0 := by
  funext i
  exact derivation_C (KaehlerDifferential.D k k[X]) (c i)

/-- On the affine line, checking the polynomial derivative in each
coordinate suffices for the full differential to vanish. -/
theorem horizontal_iff_derivative (s : ι → k[X]) :
    connection k ι s = 0 ↔ ∀ i, derivative (s i) = 0 := by
  constructor
  · intro h i
    rw [← contract_connection s i, h, Pi.zero_apply, map_zero]
  · intro h
    let D := KaehlerDifferential.D k k[X]
    have hd : mkDerivation k (D X) = D := derivation_ext (mkDerivation_X _ _)
    funext i
    change D (s i) = 0
    rw [← hd, mkDerivation_apply, h i, zero_smul]

variable [CharZero k]

/-- Horizontality forces each polynomial to be constant in characteristic zero. -/
theorem horizontal_iff_constant (s : ι → k[X]) :
    connection k ι s = 0 ↔ ∃ c : ι → k, s = fun i => C (c i) := by
  constructor
  · intro h
    refine ⟨fun i => (s i).coeff 0, ?_⟩
    exact funext fun i => eq_C_of_derivative_eq_zero ((horizontal_iff_derivative s).mp h i)
  · rintro ⟨c, rfl⟩
    exact connection_constant c

/-- Evaluation at any rational point identifies the horizontal sections
with the fiber. Its inverse takes a tuple to the constant section. -/
def horizontalEval (ι : Type*) (x : k) : LinearMap.ker (connection k ι) ≃ₗ[k] (ι → k) where
  toFun s i := aeval x (s.val i)
  invFun c := ⟨fun i => C (c i), connection_constant c⟩
  map_add' s t := by funext i; exact map_add (aeval x) (s.val i) (t.val i)
  map_smul' r s := by funext i; exact map_smul (aeval x) r (s.val i)
  left_inv s := by
    apply Subtype.ext
    obtain ⟨c, hc⟩ := (horizontal_iff_constant s.val).mp s.property
    funext i
    change C (aeval x (s.val i)) = s.val i
    rw [hc, aeval_C]
    rfl
  right_inv c := by funext i; exact aeval_C x (c i)

theorem eval_zero_iff (x : k) (s : ι → k[X]) (hs : connection k ι s = 0) :
    (fun i => aeval x (s i)) = 0 ↔ s = 0 := by
  rw [show (fun i => aeval x (s i)) = horizontalEval ι x ⟨s, hs⟩ from rfl,
    LinearEquiv.map_eq_zero_iff]
  exact Subtype.ext_iff

variable [Fintype ι] [DecidableEq ι]

/-- On a horizontal polynomial covector, the torus Chevalley zero-fiber
test at a single point detects the zero global covector. -/
theorem chevalley_at_iff (x : k) (A : (ι → k[X]) →ₗ[k[X]] k[X])
    (hA : connection k ι (fun i => A (Pi.single i 1)) = 0) :
    InChevalleyZeroFiber k (baseChangeCovector (aeval x) A) ↔ A = 0 := by
  refine (chevalley_eq_zero_iff k _).trans ?_
  rw [← (LinearEquiv.piRing k k ι k).map_eq_zero_iff,
    ← (LinearEquiv.piRing k[X] k[X] ι k[X]).map_eq_zero_iff]
  change (fun i => baseChangeCovector (aeval x) A (Pi.single i 1)) = 0 ↔ _
  simp only [baseChangeCovector_single]
  exact eval_zero_iff x _ hA

end

end GLC1.Torus.AffineLine
