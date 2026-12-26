import GLCJetIncidenceFlat
import GLCJetMomentCharts

/-! Two infinitesimal points above the vertex of the public SL₂ moment cone. -/
namespace GLCJet.Incidence
open Matrix DualNumber
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal

variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "S" => MvPolynomial (Fin 3) k ⧸ coneIdeal k
local notation "T" => Polynomial (Polynomial k)

def reduce : D →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom

theorem same_vertex :
    (diagonal ε).map (reduce k) = 0 ∧ (upper ε).map (reduce k) = 0 := by
  rw [diagonal_map,upper_map,show reduce k ε = 0 from rfl]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diagonal,upper]

theorem dual_control :
    (diagonal (ε : D)).trace = 0 ∧ diagonal (ε : D) ^ 2 = 0 ∧
    (upper (ε : D)).trace = 0 ∧ upper (ε : D) ^ 2 = 0 ∧
    diagonal (ε : D) ≠ 0 ∧ upper (ε : D) ≠ 0 ∧
    ¬splitIncident (diagonal (ε : D)) ∧ ¬hasLine (diagonal (ε : D)) ∧
    hasLine (upper (ε : D)) ∧ splitIncident (upper (ε : D)) := by
  obtain ⟨a,b⟩ := cone_diagonal (ε : D) eps_mul_eps
  obtain ⟨c,d⟩ := cone_upper (ε : D)
  have n := diagonal_obstruction (ε : D) eps_ne
  exact ⟨a,b,c,d,fun h => eps_ne (k := k) (congrArg (fun m : Mat D => m 0 0) h),
    fun h => eps_ne (k := k) (congrArg (fun m : Mat D => m 0 1) h),
    n,fun h => n (line_split h),upper_line _,line_split (upper_line _)⟩

/-- Coordinates (e,f,h) read the upper, lower and twice the first diagonal entry. -/
def reads (M : Mat D) (p : (S) →ₐ[k] D) : Prop :=
  p (eC k) = M 0 1 ∧ p (fC k) = M 1 0 ∧ p (hC k) = 2 * M 0 0

def direction : MvPolynomial (Fin 3) k →ₐ[k] D :=
  MvPolynomial.aeval fun i => if i = (2:Fin 3) then 2 * ε else 0

def diagonalPoint : (S) →ₐ[k] D :=
  Ideal.Quotient.liftₐ _ (direction k) (by
    have h : coneIdeal k ≤ RingHom.ker (direction k) := by
      apply Ideal.span_le.mpr
      rintro _ rfl
      change direction k (quad k) = 0
      rw [quad,map_add,map_pow,map_mul,map_mul,direction,
        MvPolynomial.aeval_X,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
      simp [mul_pow, show (ε : D)^2 = 0 by rw [sq,eps_mul_eps]]
    exact fun _ ha => h ha)

theorem diagonal_reads : reads k (diagonal ε) (diagonalPoint k) := by
  change direction k (MvPolynomial.X (0:Fin 3)) = 0 ∧
    direction k (MvPolynomial.X (1:Fin 3)) = 0 ∧
    direction k (MvPolynomial.X (2:Fin 3)) = 2 * ε
  simp [direction]

def firstChart : T →ₐ[k] D :=
  Polynomial.eval₂AlgHom' (Polynomial.aeval (0 : D)) ε (fun _ => Commute.all _ _)

theorem chart_upper [CharZero k] : reads k (upper ε) ((firstChart k).comp (north k)) := by
  have ht : firstChart k (t k) = ε := by
    change Polynomial.eval₂ _ _ Polynomial.X = _
    rw [Polynomial.eval₂_X]
  have hx : firstChart k (x k) = 0 := by
    change Polynomial.eval₂ (Polynomial.aeval (0 : D)).toRingHom ε (Polynomial.C Polynomial.X) = _
    rw [Polynomial.eval₂_C]
    exact Polynomial.aeval_X _
  change firstChart k (north k (eC k)) = ε ∧ firstChart k (north k (fC k)) = 0 ∧
    firstChart k (north k (hC k)) = 2 * 0
  rw [north_e,north_f,north_h]
  simp [ht,hx]

theorem no_chart_diagonal [CharZero k] (b : Bool) (p : T →ₐ[k] D) :
    ¬reads k (diagonal ε) (p.comp (chart k b)) := by
  rintro ⟨he,hf,hh⟩
  change p (chart k b (eC k)) = 0 at he
  change p (chart k b (fC k)) = 0 at hf
  change p (chart k b (hC k)) = 2 * ε at hh
  have h : (2 : D) * ε = 0 := by
    rw [← hh]
    cases b
    · change p (north k (eC k)) = 0 at he
      rw [north_e] at he
      change p (north k (hC k)) = 0
      rw [north_h,map_mul,he,mul_zero]
    · change p (south k (fC k)) = 0 at hf
      rw [south_f] at hf
      change p (south k (hC k)) = 0
      rw [south_h,map_mul,hf,mul_zero]
  rw [two_mul] at h
  have v := congrArg TrivSqZeroExt.snd h
  simp at v

end
end GLCJet.Incidence
