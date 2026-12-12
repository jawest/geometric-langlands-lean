import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Pi

/-!
# The local zero fiber for a split dual torus

Gaitsgory–Raskin, GLC I (arXiv:2405.03599v3), §1.5.4, uses that the global
nilpotent cone is the zero section. Arinkin–Gaitsgory (arXiv:1201.6343v4),
§§11.1.1–11.1.2, test nilpotence locally on the coadjoint space by the fiber
over the origin of the invariant-polynomial quotient.

Here the dual torus has points `ι → Rˣ` in split coordinates. We compute its
tangent space at the identity and the local fiber on arbitrary test algebras.
The passage to horizontal sections on the curve and the singular-support
comparison of sheaf categories are outside this calculation.
-/

set_option warningAsError true

open TrivSqZeroExt MvPolynomial

namespace GLC1.Torus

universe u

variable {ι : Type*} {R : Type u} [CommRing R]

/-- The kernel of reduction on torus points over dual numbers has coordinates
`v ↦ 1 + εv`. The inverse reads off the coefficient of ε. -/
def tangentEquiv : (ι → R) ≃
    {u : ι → (DualNumber R)ˣ // ∀ i, fst (u i).val = 1} where
  toFun v := ⟨fun i => Units.mkOfMulEqOne ((1, v i) : DualNumber R) (1, -v i)
    (by apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]), fun _ => rfl⟩
  invFun u i := snd (u.val i).val
  left_inv _ := rfl
  right_inv u := by
    apply Subtype.ext
    funext i
    exact Units.ext (TrivSqZeroExt.ext (u.property i).symm rfl)

/-- The kernel group law adds the tangent coordinates. -/
theorem tangentEquiv_add (v w : ι → R) :
    (tangentEquiv (v + w)).val = (tangentEquiv v).val * (tangentEquiv w).val := by
  funext i
  apply Units.ext
  rw [Pi.mul_apply, Units.val_mul]
  apply TrivSqZeroExt.ext <;> simp [tangentEquiv, DualNumber.snd_mul, add_comm]

/-- Inversion, the Cartan involution of GLC I §1.5.3, negates tangent vectors. -/
theorem tangentEquiv_neg (v : ι → R) :
    (tangentEquiv (-v)).val = (tangentEquiv v).val⁻¹ := by
  funext i
  exact Units.ext rfl

/-- Adjoint action in tangent coordinates, by conjugation with the constant lift. -/
def adjoint (g : ι → Rˣ) (v : ι → R) : ι → R :=
  let t := fun i => Units.map (inlHom R R).toMonoidHom (g i)
  fun i => snd ((t i * (tangentEquiv v).val i * (t i)⁻¹).val)

theorem adjoint_eq (g : ι → Rˣ) (v : ι → R) : adjoint g v = v := by
  funext i
  unfold adjoint
  dsimp only
  rw [mul_comm _ ((tangentEquiv v).val i), mul_inv_cancel_right]
  rfl

variable [DecidableEq ι] {k : Type u} [CommRing k]

/-- Invariance on algebra-valued points of the coadjoint space. The i-th
coordinate of `g • A` is `A (Ad(g⁻¹) eᵢ)`. Test algebras can have nilpotents. -/
def IsInvariant (p : MvPolynomial ι k) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (g : ι → Sˣ) (A : (ι → S) →ₗ[S] S),
    aeval (fun i => A (adjoint g⁻¹ (Pi.single i 1))) p =
      aeval (fun i => A (Pi.single i 1)) p

theorem isInvariant_all (p : MvPolynomial ι k) : IsInvariant p := by
  intro S _ _ g A
  simp only [adjoint_eq]

/-- A covector has the same values as zero on all invariant polynomials
if and only if it is zero. Each degree-one coordinate is already invariant. -/
theorem chevalley_eq_zero_iff (k : Type u) [CommRing k] [Algebra k R] [Finite ι]
    (A : (ι → R) →ₗ[R] R) :
    (∀ p : MvPolynomial ι k, IsInvariant p →
      aeval (fun i => A (Pi.single i 1)) p = aeval (0 : ι → R) p) ↔ A = 0 := by
  constructor
  · intro h
    apply LinearMap.pi_ext
    intro i x
    have hi : A (Pi.single i 1) = 0 := by
      simpa only [aeval_X, Pi.zero_apply] using h (X i) (isInvariant_all _)
    have hx : Pi.single i x = x • (Pi.single i 1 : ι → R) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [hx, map_smul, hi, smul_zero, LinearMap.zero_apply]
  · rintro rfl p _
    rfl

/-! ## Changes of linear frame and test algebra -/

variable {τ : Type*} [DecidableEq τ]

/-- A new frame sends the new coordinate vectors into the old tangent space.
The covector pulls back along this map. Individual polynomial values can
change while the zero-fiber test stays invariant. -/
theorem chevalley_changeBasis_iff (k : Type u) [CommRing k] [Algebra k R]
    [Finite ι] [Finite τ] (e : (τ → R) ≃ₗ[R] (ι → R)) (A : (ι → R) →ₗ[R] R) :
    (∀ p : MvPolynomial τ k, IsInvariant p →
      aeval (fun j => A (e (Pi.single j 1))) p = aeval (0 : τ → R) p) ↔
    (∀ p : MvPolynomial ι k, IsInvariant p →
      aeval (fun i => A (Pi.single i 1)) p = aeval (0 : ι → R) p) := by
  refine (chevalley_eq_zero_iff k (A.comp e.toLinearMap)).trans ?_
  rw [chevalley_eq_zero_iff k A]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact LinearMap.congr_fun h y
  · rintro rfl
    rfl

variable {S : Type u} [CommRing S] [Algebra k R] [Algebra k S] [Fintype ι]
    (φ : R →ₐ[k] S) (A : (ι → R) →ₗ[R] R)

/-- Extend a covector by applying the algebra map to its coefficients. -/
noncomputable def baseChangeCovector : (ι → S) →ₗ[S] S :=
  (LinearEquiv.piRing S S ι S).symm (fun i => φ (A (Pi.single i 1)))

theorem baseChangeCovector_single (i : ι) :
    baseChangeCovector φ A (Pi.single i 1) = φ (A (Pi.single i 1)) :=
  congrFun ((LinearEquiv.piRing S S ι S).apply_symm_apply
    (fun j => φ (A (Pi.single j 1)))) i

theorem baseChangeCovector_id : baseChangeCovector (AlgHom.id k R) A = A := by
  apply (LinearEquiv.piRing R R ι R).injective
  funext i
  exact baseChangeCovector_single _ A i

theorem baseChangeCovector_comp {T : Type u} [CommRing T] [Algebra k T] (ψ : S →ₐ[k] T) :
    baseChangeCovector (ψ.comp φ) A = baseChangeCovector ψ (baseChangeCovector φ A) := by
  apply (LinearEquiv.piRing T T ι T).injective
  funext i
  simp only [LinearEquiv.piRing_apply, baseChangeCovector_single, AlgHom.comp_apply]

/-- Pairing a covector with a vector commutes with extending both. -/
theorem baseChangeCovector_apply (v : ι → R) :
    baseChangeCovector φ A (φ ∘ v) = φ (A v) := by
  have hv : A v = ∑ i, v i * A (Pi.single i 1) := by
    simpa only [LinearEquiv.piRing_symm_apply, LinearEquiv.piRing_apply, smul_eq_mul]
      using (LinearMap.congr_fun ((LinearEquiv.piRing R R ι R).symm_apply_apply A) v).symm
  rw [hv]
  simp only [baseChangeCovector, LinearEquiv.piRing_symm_apply, Function.comp_apply,
    smul_eq_mul, map_sum, map_mul]

/-- The whole polynomial evaluation, including its constants, commutes with base change. -/
theorem baseChangeCovector_aeval (p : MvPolynomial ι k) :
    aeval (fun i => baseChangeCovector φ A (Pi.single i 1)) p =
      φ (aeval (fun i => A (Pi.single i 1)) p) := by
  simp only [baseChangeCovector_single, comp_aeval_apply]

theorem chevalley_baseChange
    (h : ∀ p : MvPolynomial ι k, IsInvariant p →
      aeval (fun i => A (Pi.single i 1)) p = aeval (0 : ι → R) p) :
    ∀ p : MvPolynomial ι k, IsInvariant p →
      aeval (fun i => baseChangeCovector φ A (Pi.single i 1)) p = aeval (0 : ι → S) p := by
  intro p hp
  rw [baseChangeCovector_aeval, h p hp, comp_aeval_apply]
  simp only [Pi.zero_apply, map_zero]
  rfl

theorem chevalley_baseChange_iff (hφ : Function.Injective φ) :
    (∀ p : MvPolynomial ι k, IsInvariant p →
      aeval (fun i => baseChangeCovector φ A (Pi.single i 1)) p = aeval (0 : ι → S) p) ↔
    (∀ p : MvPolynomial ι k, IsInvariant p →
      aeval (fun i => A (Pi.single i 1)) p = aeval (0 : ι → R) p) := by
  refine ⟨fun h p hp => hφ ?_, chevalley_baseChange φ A⟩
  rw [← baseChangeCovector_aeval, h p hp, comp_aeval_apply]
  simp only [Pi.zero_apply, map_zero]
  rfl

end GLC1.Torus
