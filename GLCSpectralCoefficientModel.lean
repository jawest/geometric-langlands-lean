import GLCSpectralStrictQis
import Mathlib.Algebra.Polynomial.Coeff

/-! # Recover a strict graded complex by coefficient expansion -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

variable (C : Data k V)

structure Model (W : Type u) [AddCommGroup W] [Module k W] where
  read : W →ₗ[k] V
  inj : Function.Injective read
  full : ∀ j, ∀ y ∈ C.gr j, ∃ x, read x = y
  d : Module.End k W
  t : Module.End k W
  chain : ∀ x, read (d x) = C.δ (read x)
  variableMap : ∀ x, read (t x) = C.T (read x)

variable {C} (A : Model C W)

def model : Data k W where
  gr j := (C.gr j).comap A.read
  δ := A.d
  T := A.t
  up j x h := by rw [Submodule.mem_comap, A.chain]; exact C.up j _ h
  two j x h := by rw [Submodule.mem_comap, A.variableMap]; exact C.two j _ h
  sq x := A.inj (by rw [A.chain, A.chain, C.sq, map_zero])
  commute x := A.inj (by rw [A.chain, A.variableMap, A.variableMap, A.chain, C.commute])

def expansion : Morph (model A) C := ⟨A.read,fun _ _ h => h,A.chain,A.variableMap⟩

theorem expansion_iso : IsIso (induced (expansion A)) := by
  suffices h : ∀ j, IsIso ((induced (expansion A)).f j) by
    letI := h
    exact HomologicalComplex.Hom.isIso_of_components _
  intro j
  let f := (induced (expansion A)).f j
  haveI : Mono f := (ModuleCat.mono_iff_injective _).mpr fun _ _ h =>
    Subtype.ext (A.inj (congrArg Subtype.val h))
  haveI : Epi f := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨x,hx⟩ := A.full _ _ y.property
    exact ⟨⟨x,show A.read x ∈ C.gr j from hx.symm ▸ y.property⟩,Subtype.ext hx⟩
  exact isIso_of_mono_of_epi f

open scoped Polynomial

theorem finite_coeff (a : ℕ → k) (N : ℕ) (ha : ∀ j > N, a j = 0) :
    ∃ p : k[X], ∀ n, p.coeff n = a n := by
  classical
  let f := Finsupp.onFinset (Finset.range (N+1)) a
    (fun j h => Finset.mem_range.mpr (by by_contra e; exact h (ha j (by omega))))
  exact ⟨(Polynomial.toFinsuppIsoLinear k).symm f,fun _ => rfl⟩

theorem multiplication_action (D : Data k V) [Module k[X] V] [IsScalarTower k k[X] V]
    (h : ∀ x, D.T x = Polynomial.X (R := k) • x)
    (p : k[X]) (x : V) : action D p x = p • x := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [action, Polynomial.aeval_C]
    change a • x = Polynomial.C a • x
    exact (IsScalarTower.algebraMap_smul k[X] a x).symm
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, map_mul, Module.End.mul_apply,
      action_X, h, ih, mul_smul Polynomial.X (Polynomial.C a * Polynomial.X ^ n) x]

end
end GLCSpectral.Koszul
