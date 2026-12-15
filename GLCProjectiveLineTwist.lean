import GLCProjectiveLineGluing
import GLCSchemeFrameChange

/-!
# Rank-one module gluing data for the two-chart model

On the common open D(X), compare actual pullbacks of the two regular
tilde modules. The transition from infinity to zero multiplies by X^z.
The infinity projection already incorporates inversion.
-/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial
open GLCSchemeModulePullback GLCSchemeModuleScalar
open LaurentPolynomial (T)
set_option warningAsError true
set_option maxHeartbeats 350000

namespace GLC1.ProjectiveLine.Twist
noncomputable section
universe u

local notation "𝒪₁" Z => SheafOfModules.unit (Scheme.ringCatSheaf Z)

section
variable {Z : Scheme.{u}}

private theorem scalar_top (a s : Γ(Z, ⊤)) :
    (scalar a).val.app (op (⊤ : Z.Opens)) s = s * a := by
  rw [scalar_app]
  change s * Z.presheaf.map (𝟙 _) a = s * a
  rw [Z.presheaf.map_id]
  rfl

private theorem scalar_cancel (a b : Γ(Z, ⊤)) (h : a * b = 1) :
    scalar a ≫ scalar b = 𝟙 (𝒪₁ Z) := by
  apply ((𝒪₁ Z).unitHomEquiv.trans (sectionsTop _)).injective
  change (scalar b).val.app (op (⊤ : Z.Opens))
    ((scalar a).val.app (op (⊤ : Z.Opens)) (1 : Γ(Z, ⊤))) = (1 : Γ(Z, ⊤))
  rw [scalar_atOne, scalar_top, h]

variable {R : Type u} [CommRing R]
local notation "M₀" => ModuleCat.of R R

/-- Pull a genuine tilde numerator back using the unit of the module adjunction. -/
def numerator (f : Z ⟶ Spec (.of R)) (p : R) :
    ((pull f).obj (tilde M₀)).val.obj (op ⊤) :=
  ((SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).unit.app
    (tilde M₀)).val.app (op ⊤) (Tilde.const M₀ p 1 ⊤ (fun _ _ => Submonoid.one_mem _))

def trivial (f : Z ⟶ Spec (.of R)) :
    (pull f).obj (tilde M₀) ≅ (𝒪₁ Z) :=
  pullFrame (M := M₀) (LinearEquiv.refl R R) f

theorem trivial_numerator (f : Z ⟶ Spec (.of R)) (p : R) :
    (trivial f).hom.val.app (op (⊤ : Z.Opens)) (numerator f p) =
      f.appTop ((Scheme.ΓSpecIso (.of R)).inv p) := by
  let e : M₀ ≃ₗ[R] M₀ := LinearEquiv.refl R R
  have h : (SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _
      (trivial f).hom = (GLCAffineTildeUnit.frameIso e).hom ≫ toPushUnit f := by
    change (SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _
      ((pull f).map (GLCAffineTildeUnit.frameIso e).hom ≫ (pullUnitIso f).hom) = _
    rw [Adjunction.homEquiv_naturality_left, pullUnitIso_transpose]
  rw [Adjunction.homEquiv_unit] at h
  let t := Tilde.const M₀ p 1 ⊤ (fun _ _ => Submonoid.one_mem _)
  have ht := congrArg (fun g : tilde M₀ ⟶ (push f).obj (𝒪₁ Z) =>
    g.val.app (op ⊤) t) h
  refine ht.trans ?_
  change (toPushUnit f).val.app (op ⊤) ((GLCAffineTildeUnit.frameIso e).hom.val.app (op ⊤) t) = _
  dsimp only [t]
  rw [GLCSchemeFrameChange.frame_onGlobal, toPushUnit_app]
  rfl

end

open TwoChart
variable (k : Type u) [Field k]
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)

/-- Use the actual projections of the chart pullback in its D(X) coordinates. -/
def projection (i : Side.{u}) : W₀ ⟶ A₀ :=
  (overlapIso k).hom ≫ match i with
    | Side.zero => Limits.pullback.fst _ _
    | Side.infinity => Limits.pullback.snd _ _

/-- The common overlap is the scheme intersection, including its two maps. -/
theorem intersection : IsPullback (projection k Side.zero) (projection k Side.infinity)
    (chartMap k Side.zero) (chartMap k Side.infinity) := by
  change IsPullback ((overlapIso k).hom ≫ Limits.pullback.fst _ _)
    ((overlapIso k).hom ≫ Limits.pullback.snd _ _) _ _
  rw [first, second]
  exact TwoChart.isPullback k

/-- On this two-member cover every mixed triple intersection is the same
open W. The maps below compare the two sheaves after restriction to W. -/
structure Datum where
  obj : Side.{u} → (A₀).Modules
  change : ∀ i j, (pull (projection k i)).obj (obj i) ≅ (pull (projection k j)).obj (obj j)
  identity : ∀ i, (change i i).hom = 𝟙 _
  cocycle : ∀ i j l, (change i j).hom ≫ (change j l).hom = (change i l).hom

def coeff : Γ(W₀, ⊤) ≃+* LaurentPolynomial k :=
  (Overlap.punctured k).topIso.commRingCatIsoToRingEquiv.trans (Overlap.scalars k)

def power (z : ℤ) : Γ(W₀, ⊤) := (coeff k).symm (T z)

theorem power_inv (z : ℤ) : power k z * power k (-z) = 1 := by
  apply (coeff k).injective
  rw [power, power, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]

def scale (z : ℤ) : (𝒪₁ W₀) ≅ (𝒪₁ W₀) where
  hom := scalar (power k z)
  inv := scalar (power k (-z))
  hom_inv_id := scalar_cancel _ _ (power_inv k z)
  inv_hom_id := scalar_cancel _ _ ((mul_comm _ _).trans (power_inv k z))

/-- The same regular tilde module is used in each of the two affine charts. -/
abbrev chartLine : (A₀).Modules := tilde (ModuleCat.of k[X] k[X])

abbrev restricted (i : Side.{u}) : (W₀).Modules :=
  (pull (projection k i)).obj (chartLine k)

private def commonFrame (z : ℤ) (i : Side.{u}) : restricted k i ≅ (𝒪₁ W₀) :=
  match i with
  | Side.zero => trivial (projection k Side.zero)
  | Side.infinity => trivial (projection k Side.infinity) ≪≫ scale k z

/-- The integer twist as module-sheaf gluing data. -/
def twist (z : ℤ) : Datum k where
  obj _ := chartLine k
  change i j := commonFrame k z i ≪≫ (commonFrame k z j).symm
  identity i := (commonFrame k z i).hom_inv_id
  cocycle i j l := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

theorem change_identity (z : ℤ) (i : Side.{u}) :
    ((twist k z).change i i).hom = 𝟙 _ := (twist k z).identity i

/-- The diagonal transition is the restriction of the identity on the whole chart. -/
theorem change_diagonal (z : ℤ) (i : Side.{u}) :
    ((twist k z).change i i).hom =
      (pull (projection k i)).map (𝟙 (chartLine k)) := by
  rw [change_identity, (pull (projection k i)).map_id]
  rfl

theorem change_inverse (z : ℤ) (i j : Side.{u}) :
    ((twist k z).change i j).hom ≫ ((twist k z).change j i).hom = 𝟙 _ := by
  rw [(twist k z).cocycle, (twist k z).identity]

/-- Changing frames and back fixes every section over every smaller open. -/
theorem change_roundtrip (z : ℤ) (i j : Side.{u}) (V : (W₀).Opens)
    (s : (restricted k i).val.obj (op V)) :
    ((twist k z).change j i).hom.val.app (op V)
      (((twist k z).change i j).hom.val.app (op V) s) = s :=
  congrArg (fun f : restricted k i ⟶ restricted k i => f.val.app (op V) s)
    (change_inverse k z i j)

theorem change_frame (z : ℤ) :
    ((twist k z).change Side.infinity Side.zero).hom ≫ (trivial (projection k Side.zero)).hom =
      (trivial (projection k Side.infinity)).hom ≫ scalar (power k z) := by
  change ((_ ≫ scalar (power k z)) ≫ (trivial (projection k Side.zero)).inv) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem reverse_frame (z : ℤ) :
    ((twist k z).change Side.zero Side.infinity).hom ≫ (trivial (projection k Side.infinity)).hom =
      (trivial (projection k Side.zero)).hom ≫ scalar (power k (-z)) := by
  change (_ ≫ scalar (power k (-z)) ≫ (trivial (projection k Side.infinity)).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

def inFrame (i : Side.{u}) (V : (W₀).Opens)
    (s : (restricted k i).val.obj (op V)) : Γ(W₀, V) :=
  (trivial (projection k i)).hom.val.app (op V) s

/-- On every open, the sheaf morphism multiplies by the restriction of X^z. -/
theorem change_app (z : ℤ) (V : (W₀).Opens)
    (s : (restricted k Side.infinity).val.obj (op V)) :
    inFrame k Side.zero V
      (((twist k z).change Side.infinity Side.zero).hom.val.app (op V) s) =
    inFrame k Side.infinity V s *
      (W₀).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (power k z) :=
  congrArg (fun f : restricted k Side.infinity ⟶ (𝒪₁ W₀) => f.val.app (op V) s)
    (change_frame k z)

/-- Evaluate the actual map on a pulled-back numerator, in the zero-chart frame. -/
theorem change_numerator (z : ℤ) (q : k[X]) :
    coeff k ((trivial (projection k Side.zero)).hom.val.app (op ⊤)
      (((twist k z).change Side.infinity Side.zero).hom.val.app (op ⊤)
        (numerator (projection k Side.infinity) q))) = LaurentPolynomial.invert q.toLaurent * T z := by
  have h := congrArg (fun f : restricted k Side.infinity ⟶ (𝒪₁ W₀) =>
    f.val.app (op ⊤) (numerator (projection k Side.infinity) q)) (change_frame k z)
  refine (congrArg (fun s : Γ(W₀, ⊤) => coeff k s) h).trans ?_
  change coeff k ((scalar (power k z)).val.app (op (⊤ : (W₀).Opens))
    ((trivial (projection k Side.infinity)).hom.val.app (op ⊤)
      (numerator (projection k Side.infinity) q))) = _
  rw [scalar_top, trivial_numerator, map_mul, power, RingEquiv.apply_symm_apply]
  exact congrArg (· * T z) (second_polynomial k q)

/-- Matching in the actual pulled-back modules is precisely the Laurent equation. -/
theorem matching_iff (z : ℤ) (p q : k[X]) :
    numerator (projection k Side.zero) p =
      ((twist k z).change Side.infinity Side.zero).hom.val.app (op ⊤)
        (numerator (projection k Side.infinity) q) ↔
    p.toLaurent = LaurentPolynomial.invert q.toLaurent * T z := by
  let e := trivial (projection k Side.zero)
  have hi : Function.Injective (fun s => coeff k (e.hom.val.app (op ⊤) s)) := by
    intro s t h
    have he := (coeff k).injective h
    have hinv (x : (restricted k Side.zero).val.obj (op ⊤)) :
        e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) x) = x :=
      congrArg (fun f : restricted k Side.zero ⟶ restricted k Side.zero =>
        f.val.app (op ⊤) x) e.hom_inv_id
    exact (hinv s).symm.trans ((congrArg (fun a : Γ(W₀, ⊤) =>
      e.inv.val.app (op ⊤) a) he).trans (hinv t))
  rw [← hi.eq_iff]
  dsimp only [e]
  rw [change_numerator, trivial_numerator]
  exact iff_of_eq (congrArg (fun a => a = LaurentPolynomial.invert q.toLaurent * T z)
    (first_polynomial k p))

end
end GLC1.ProjectiveLine.Twist
