import GLCAffineCartierNaturality
import GLCAffineCartierNumerator
import GLCAffineTildeHomEquiv

/-!
# Global numerators for associated modules

A section vanishing on D(f) is killed by a power of f. Work with local
fractions and take a uniform exponent by compactness of Spec. Applying
this to differences with numerators gives surjectivity on global sections
for arbitrary modules, without a finiteness hypothesis.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeHomEquiv GLCAffineTildeFunctor
namespace GLCAffineCartier.Full
open Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
local notation "S" => M.tildeInModuleCat.obj (op (⊤ : Opens (PrimeSpectrum.Top R)))
local notation "D" => PrimeSpectrum.basicOpen

private theorem local_num (s : S) (x : PrimeSpectrum R) :
    ∃ (g d : R) (m : M), x ∈ D g ∧ d ∉ x.asIdeal ∧
      ∀ y ∈ D g, d • s.val ⟨y, trivial⟩ =
        LocalizedModule.mk m (1 : y.asIdeal.primeCompl) := by
  obtain ⟨U, hx, i, m, d, hd, h⟩ := Tilde.exists_const M ⊤ s x trivial
  obtain ⟨_, ⟨g, rfl⟩, hg, hU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen x hx
  refine ⟨g, d, m, hg, hd x hx, ?_⟩
  intro y hy
  have e : s.val ⟨y, trivial⟩ = LocalizedModule.mk m
      (⟨d, hd y (hU hy)⟩ : y.asIdeal.primeCompl) :=
    congrFun (Subtype.ext_iff.mp h.symm) ⟨y, hU hy⟩
  rw [e, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  exact ⟨1, by simp⟩

private theorem kill_num (m : M) (g : R)
    (h : ∀ y ∈ D g, LocalizedModule.mk m (1 : y.asIdeal.primeCompl) = 0) :
    ∃ n : ℕ, g ^ n • m = 0 := by
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M m)
  change g ∈ I.radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hJ, hp⟩
  by_contra hg
  let y : PrimeSpectrum R := ⟨J, hp⟩
  have he : LocalizedModule.mk m (1 : y.asIdeal.primeCompl) =
      LocalizedModule.mk (0 : M) 1 := by rw [h y hg]; simp
  obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp he
  exact t.property (hJ (show (t : R) • m = 0 by simpa using ht))

theorem kill_global (s : S) (f : R) (h : ∀ y ∈ D f, s.val ⟨y, trivial⟩ = 0) :
    ∃ n : ℕ, f ^ n • s = 0 := by
  classical
  have local_pow (x : PrimeSpectrum R) :
      ∃ (g : R) (n : ℕ), x ∈ D g ∧ ∀ y ∈ D g, f ^ n • s.val ⟨y, trivial⟩ = 0 := by
    obtain ⟨g, d, m, hg, hd, hs⟩ := local_num M s x
    obtain ⟨n, hn⟩ := kill_num M m (f * g) (by
      rw [PrimeSpectrum.basicOpen_mul]
      intro y hy
      rw [← hs y hy.2, h y hy.1, smul_zero])
    refine ⟨g * d, n, ?_, ?_⟩
    · rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨hg, hd⟩
    rw [PrimeSpectrum.basicOpen_mul]
    intro y hy
    apply LocalizedModule.eq_zero_of_smul_eq_zero d hy.2
    rw [smul_comm, hs y hy.1]
    apply LocalizedModule.eq_zero_of_smul_eq_zero (g ^ n) (pow_mem (show g ∈ y.asIdeal.primeCompl from hy.1) n)
    rw [smul_comm, ← mul_smul, ← mul_pow, LocalizedModule.smul'_mk, hn]
    simp
  choose g n hg hn using local_pow
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (D (g x) : Set (PrimeSpectrum R))) (fun x => (D (g x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hg x⟩)
  refine ⟨t.sup n, Subtype.ext (funext fun y => ?_)⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y.val))
  obtain ⟨k, hk⟩ := Nat.le.dest (Finset.le_sup (f := n) hx)
  change f ^ (t.sup n) • s.val ⟨y.val, trivial⟩ = 0
  rw [← hk, pow_add, mul_smul, smul_comm, hn x y.val hy, smul_zero]

theorem whole_surjective : Function.Surjective (Tilde.toOpen M ⊤) := by
  intro s
  let L : M →ₗ[R] S := (Tilde.toOpen M ⊤).hom
  let J : Ideal R := L.range.comap (LinearMap.toSpanSingleton R S s)
  have top : J = ⊤ := by
    by_contra bad
    obtain ⟨I, hI, le⟩ := Ideal.exists_le_maximal J bad
    let x : PrimeSpectrum R := ⟨I, hI.isPrime⟩
    obtain ⟨g, d, m, hg, hd, hs⟩ := local_num M s x
    obtain ⟨n, hn⟩ := kill_global M (d • s - L m) g (by
      intro y hy
      change d • s.val ⟨y, trivial⟩ - LocalizedModule.mk m (1 : y.asIdeal.primeCompl) = 0
      exact sub_eq_zero.mpr (hs y hy))
    have hmem : g ^ n * d ∈ J := by
      change ∃ b : M, L b = (g ^ n * d) • s
      rw [smul_sub, sub_eq_zero] at hn
      exact ⟨g ^ n • m, by rw [map_smul, mul_smul, hn]⟩
    exact (mul_mem (pow_mem (show g ∈ x.asIdeal.primeCompl from hg) n)
      (show d ∈ x.asIdeal.primeCompl from hd)) (le hmem)
  have h1 : (1 : R) ∈ J := top.symm ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))
  change ∃ m : M, L m = (1 : R) • s at h1
  rw [one_smul] at h1
  exact h1

theorem numerator_bijective : Function.Bijective (numeratorMap M) :=
  ⟨numerator_injective M, whole_surjective M⟩

theorem tilde_full {N : ModuleCat.{u} R} (f : tilde M ⟶ tilde N) :
    ∃ a : M ⟶ N, (tildeFunctor R).map a = f := by
  let e := LinearEquiv.ofBijective (numeratorMap N).hom (numerator_bijective N)
  let a : M ⟶ N := homEquiv M (tilde N) f ≫
    ModuleCat.ofHom (X := GLCAffineTildeLocalQuotient.Global (tilde N)) (Y := N) e.symm.toLinearMap
  refine ⟨a, hom_ext_of_numerator M fun x => ?_⟩
  refine (Descent.tilde_numerator a x).trans ?_
  exact e.apply_symm_apply (homEquiv M (tilde N) f x)

end
end GLCAffineCartier.Full
