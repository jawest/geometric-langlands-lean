import GLCAffineCartierSections

/-! The Leibniz rule with arbitrary regular functions on every affine open. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
namespace GLCAffineCartier.Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

variable {R : Type u} [CommRing R] {p : ℕ} [NeZero p]
  (d : Operator R p R)

section
variable {M N T : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [CommRing T] [Algebra R T] [Module T N] [IsScalarTower R T N]
  (D : Operator R p M) (S : Submonoid R)
  (f : M →ₗ[R] N) [IsLocalizedModule S f] [IsLocalization S T]

theorem local_leibniz (h : ∀ a x, D.op (a • x) = d.op a • x + a • D.op x)
    (a : T) (y : N) :
    D.value S f (a • y) =
      d.value S (Algebra.linearMap R T) a • y + a • D.value S f y := by
  obtain ⟨t, b, e⟩ := Operator.clear S (Algebra.linearMap R T) p a
  have hb (x : N) : (t : R) ^ p • a • x = b • x := by
    rw [← smul_assoc, e, Algebra.linearMap_apply, IsScalarTower.algebraMap_smul]
  apply Operator.cancel (p := p) S f t
  rw [← D.smul, hb, D.leibniz S f d.op h, smul_add, hb, ← smul_assoc,
    d.cleared S _ t b e, Algebra.linearMap_apply, IsScalarTower.algebraMap_smul]
end

local notation "A" => Spec (CommRingCat.of R)
local notation "S" q => Ideal.primeCompl (PrimeSpectrum.asIdeal q)
local notation "j" q => Algebra.linearMap R (Localization.AtPrime (PrimeSpectrum.asIdeal q))

private def scalarGerm (q : PrimeSpectrum.Top R) : Localization.AtPrime q.asIdeal → Localization.AtPrime q.asIdeal :=
  d.value (S q) (j q)

def derive (U : (A).Opens) (a : Γ(A, U)) : Γ(A, U) :=
  ⟨fun q => scalarGerm d q.1 (a.1 q), fun q => by
    obtain ⟨V, hv, i, b, s, e⟩ := a.2 q
    refine ⟨V, hv, i, d.op (s ^ (p - 1) • b), s ^ p, fun t => ?_⟩
    let r : S t.1 := ⟨s, (e t).1⟩
    refine ⟨show s ^ p ∈ S t.1 from pow_mem r.property _, ?_⟩
    have he : s • a.1 (i t) = (j t.1) b := by
      rw [Algebra.smul_def, mul_comm]
      exact (e t).2
    have h : s ^ p • a.1 (i t) = (j t.1) (s ^ (p - 1) • b) := by
      rw [← Operator.raise p, he, map_smul]
    have l := d.cleared (S t.1) (j t.1) (y := a.1 (i t)) r _ h
    rw [Algebra.smul_def, mul_comm] at l
    exact l⟩

theorem derive_res {U V : (A).Opens} (i : V ⟶ U) (a : Γ(A, U)) :
    derive d V ((A).presheaf.map i.op a) = (A).presheaf.map i.op (derive d U a) := rfl

theorem derive_toOpen (U : (A).Opens) (a : R) :
    derive d U (StructureSheaf.toOpen R U a) = StructureSheaf.toOpen R U (d.op a) :=
  Subtype.ext (funext fun q => d.numerator (S q.1) (j q.1) a)

def Leibniz {F : (A).Modules} (L : SectionOp F) : Prop :=
  ∀ (U : (A).Opens) (a : Γ(A, U)) (x : Sec F U),
    L.app U (a • x) = derive d U a • x + a • L.app U x

theorem action_leibniz (M : ModuleCat.{u} R) (D : Operator R p M)
    (h : ∀ a x, D.op (a • x) = d.op a • x + a • D.op x) :
    Leibniz d (action M D) := by
  intro U a x
  apply Subtype.ext
  funext q
  exact local_leibniz d D (S q.1) (LocalizedModule.mkLinearMap (S q.1) M) h (a.1 q) (x.1 q)

end
end GLCAffineCartier.Regular
