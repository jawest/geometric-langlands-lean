import GLCAffineCartierLocalization

/-!
# Horizontal kernels commute with localization

The downstairs variable Y acts by X^p. For a horizontal fraction, its
numerator can have nonzero derivative killed on localization. Multiplying
both numerator and denominator by another power of X^p removes this torsion.
-/

open CategoryTheory Polynomial GLCAffineOperator
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "Sₓ" => Submonoid.powers (X : k[X])
local notation "H" => CategoryTheory.Equivalence.inverse (equivalence k p)

variable {P Q : Differential k p}

def underlying (P : Differential k p) (x : (H).obj P) : P.carrier :=
  (show invariant P from x).val

theorem underlying_power (P : Differential k p) (n : ℕ) (x : (H).obj P) :
    underlying P ((X : k[X]) ^ n • x) = ((X : k[X]) ^ p) ^ n • underlying P x := by
  change expand k p (X ^ n) • underlying P x = _
  rw [map_pow, expand_X]

theorem underlying_horizontal (P : Differential k p) (x : (H).obj P) :
    P.conn.op (underlying P x) = 0 := (show invariant P from x).property

theorem underlying_injective (P : Differential k p) : Function.Injective (underlying P) :=
  Subtype.val_injective

variable (f : HorizontalHom P Q)

/-- Localizing a horizontal section is the actual inverse Cartier functor on f. -/
abbrev kernelMap : (H).obj P →ₗ[k[X]] (H).obj Q := ((H).map f).hom

theorem kernelMap_apply (x : (H).obj P) :
    underlying Q (kernelMap f x) = f.hom (underlying P x) := rfl

variable [IsLocalizedModule (Submonoid.powers (X : k[X])) f.hom]

theorem horizontal_numerator (y : (H).obj Q) :
    ∃ n : ℕ, ∃ x : (H).obj P, (X : k[X]) ^ n • y = kernelMap f x := by
  obtain ⟨n, x, e⟩ := clear_power p f.hom (underlying Q y)
  have hx : f.hom (P.conn.op x) = f.hom 0 := by
    rw [f.comm x, ← e, connection_power, underlying_horizontal, smul_zero, map_zero]
  obtain ⟨m, hm⟩ := kill_power p f.hom hx
  have hz : P.conn.op (((X : k[X]) ^ p) ^ m • x) = 0 := by
    rw [connection_power, hm, smul_zero]
  refine ⟨m + n, (show invariant P from ⟨_, hz⟩), underlying_injective Q ?_⟩
  rw [underlying_power, pow_add, mul_smul, e, kernelMap_apply]
  exact (map_smul f.hom _ _).symm

theorem kernel_localization : IsLocalizedModule Sₓ (kernelMap f) where
  map_units s := by
    have t : upstairs k p Q := local_target f.hom
    exact ((local_iff k p Q).mpr t).map_units s
  surj' y := by
    obtain ⟨n, x, e⟩ := horizontal_numerator f y
    exact ⟨(x, ⟨_, n, rfl⟩), e⟩
  exists_of_eq {x y} h := by
    have e := congrArg (underlying Q) h
    rw [kernelMap_apply, kernelMap_apply] at e
    obtain ⟨n, hn⟩ := kill_power p f.hom e
    refine ⟨⟨_, n, rfl⟩, underlying_injective P ?_⟩
    exact (underlying_power P n x).trans (hn.trans (underlying_power P n y).symm)

/-- Canonical k[Y]-linear comparison for any horizontal localization map. -/
def kernelEquiv : LocalizedModule Sₓ ((H).obj P) ≃ₗ[k[X]] (H).obj Q := by
  letI := kernel_localization f
  exact IsLocalizedModule.iso Sₓ (kernelMap f)

theorem kernelEquiv_map (x : (H).obj P) :
    kernelEquiv f (LocalizedModule.mkLinearMap Sₓ _ x) = kernelMap f x := by
  letI := kernel_localization f
  exact (kernelEquiv f).eq_symm_apply.mp (IsLocalizedModule.iso_symm_apply Sₓ (kernelMap f) x).symm

theorem kernelEquiv_fraction (x : (H).obj P) (n : ℕ) :
    ((X : k[X]) ^ p) ^ n • underlying Q (kernelEquiv f
      (LocalizedModule.mk x (⟨_, n, rfl⟩ : Sₓ))) = f.hom (underlying P x) := by
  rw [← underlying_power, ← map_smul, LocalizedModule.smul'_mk]
  change underlying Q (kernelEquiv f (LocalizedModule.mk
    ((⟨_, n, rfl⟩ : Sₓ) • x) (⟨_, n, rfl⟩ : Sₓ))) = _
  rw [LocalizedModule.mk_cancel, ← LocalizedModule.mkLinearMap_apply, kernelEquiv_map,
    kernelMap_apply]

/-- In particular H(P)[Y⁻¹] ≃ H(P[X⁻¹]) for every affine chart module. -/
def chartKernelEquiv (P : Differential k p) :
    LocalizedModule Sₓ ((H).obj P) ≃ₗ[k[X]] (H).obj (onPuncture P).obj := by
  letI := chartMap_localization P
  exact kernelEquiv (chartMap P)

end
end GLCAffineCartier.Punctured
