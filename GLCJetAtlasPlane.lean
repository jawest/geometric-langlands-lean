import GLCJetAtlasChange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two genuinely different charts on the same plane. -/
open MvPolynomial
namespace GLCJet.Atlas
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 185000

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "S" => MvPolynomial Bool ℚ

theorem planeEtale (A : Type) [CommRing A] : Algebra.FormallyEtale A A := by
  constructor
  intro T _ _ J _
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨Algebra.ofId A T,Subsingleton.elim _ _⟩⟩

def flipPlane : P →ₐ[ℚ] P :=
  MvPolynomial.aeval ![X 1 + (X 0 + X 1)^2, X 0 - (X 0 + X 1)^2]

theorem involutive : Function.Involutive flipPlane := by
  have h : flipPlane.comp flipPlane = AlgHom.id ℚ P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [flipPlane] <;> ring
  exact fun p => DFunLike.congr_fun h p

def alternate : S →ₐ[ℚ] P :=
  flipPlane.comp (renameEquiv ℚ finTwoEquiv.symm).toAlgHom

local instance altAlg : Algebra S P := alternate.toRingHom.toAlgebra

local instance altTower : IsScalarTower ℚ S P :=
  IsScalarTower.of_algebraMap_eq (fun a => (alternate.commutes a).symm)

attribute [local instance] planeEtale
local instance altEtale : Algebra.FormallyEtale S P :=
  Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId S P)
      (involutive.bijective.comp (renameEquiv ℚ finTwoEquiv.symm).bijective))

local notation "p" => coord ℚ (Fin 2) P 0
local notation "q" => coord ℚ (Fin 2) P 1

theorem alternate_y :
    coord ℚ Bool P true = p - (p + q)^2 := by
  change flipPlane (rename finTwoEquiv.symm (X true)) =
    (X 0 : P) - (X 0 + X 1)^2
  rw [rename_X,show finTwoEquiv.symm true = 1 from rfl]
  simp [flipPlane]

def xy : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

theorem xy_lt : xy.degree < 3 := by
  rw [xy,Finsupp.degree_add,Finsupp.degree_single,Finsupp.degree_single]
  decide

theorem signed_change :
    CoefficientJet.lowCoeff P (Fin 2) 3 xy xy_lt
      (changePair ℚ Bool (Fin 2) P 2 (Ideal.Quotient.mk _ (X true))) = -2 := by
  rw [change_variable,alternate_y,map_sub (endpoint ℚ (Fin 2) P 2),map_pow (endpoint ℚ (Fin 2) P 2),
    map_add (endpoint ℚ (Fin 2) P 2),endpoint_coord,endpoint_coord]
  let a := Finsupp.single (0 : Fin 2) (1 : ℕ)
  let b := Finsupp.single (1 : Fin 2) (1 : ℕ)
  have ha : a ≠ xy := by
    intro e
    have h := congrArg (fun f : Fin 2 →₀ ℕ => f 1) e
    simp [a,xy,Finsupp.single_apply] at h
  have hb : b ≠ xy := by
    intro e
    have h := congrArg (fun f : Fin 2 →₀ ℕ => f 0) e
    simp [b,xy,Finsupp.single_apply] at h
  have haa : a + a ≠ xy := by
    intro e
    have h := congrArg (fun f : Fin 2 →₀ ℕ => f 1) e
    simp [a,xy,Finsupp.single_apply] at h
  have hbb : b + b ≠ xy := by
    intro e
    have h := congrArg (fun f : Fin 2 →₀ ℕ => f 0) e
    simp [b,xy,Finsupp.single_apply] at h
  rw [← map_add,← map_pow,← map_sub,← map_sub]
  change coeff xy (C p + X 0 - (C p + X 0 + (C q + X 1)) ^ 2 -
    (C (p - (p+q)^2) : MvPolynomial (Fin 2) P)) = _
  have poly : C p + X 0 - (C p + X 0 + (C q + X 1)) ^ 2 -
      (C (p - (p+q)^2) : MvPolynomial (Fin 2) P) =
      X 0 - C (2*(p+q)) * (X 0 + X 1) - X 0 * X 0 - X 1 * X 1 -
      X 0 * X 1 - X 0 * X 1 := by
    simp only [map_sub,map_pow,map_add,map_mul,map_ofNat]
    ring
  rw [poly]
  simp only [coeff_sub,coeff_C_mul,coeff_add,show (X 0 : MvPolynomial (Fin 2) P) =
    monomial a 1 from rfl,show (X 1 : MvPolynomial (Fin 2) P) = monomial b 1 from rfl,
    monomial_mul,coeff_monomial,ha,hb,haa,hbb,show a + b = xy from rfl,if_false,if_true]
  ring

end
end GLCJet.Atlas
