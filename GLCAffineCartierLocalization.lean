import GLCAffineCartierDenominators

/-!
# Localizing a p-flat connection at the coordinate

Localize the k[X^p]-linear operator, then check the Leibniz identity over
k[X] and nilpotence by clearing a horizontal denominator. This applies to
any model of the module localization, including Mathlib's LocalizedModule.
-/

open CategoryTheory Polynomial GLCAffineTaylor GLCAmitsurConnection
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "S₀" => scalars k p
local notation "Sₓ" => Submonoid.powers (X : k[X])
local notation "Y₀" => coordinates k p X

section
variable (P : Differential k p)
  {N : Type u} [AddCommGroup N] [Module k[X] N]
  (f : P.carrier →ₗ[k[X]] N) [IsLocalizedModule (Submonoid.powers (X : k[X])) f]

def localOperator : N →ₗ[S₀] N := by
  letI := restrict_localization p f
  exact IsLocalizedModule.map (Submonoid.powers Y₀)
    (f.restrictScalars S₀) (f.restrictScalars S₀) (operator p P.conn)

theorem localOperator_map (x : P.carrier) :
    localOperator P f (f x) = f (P.conn.op x) := by
  letI := restrict_localization p f
  exact IsLocalizedModule.map_apply (Submonoid.powers Y₀)
    (f.restrictScalars S₀) (f.restrictScalars S₀) (operator p P.conn) x

theorem localOperator_power (n : ℕ) (y : N) :
    localOperator P f (((X : k[X]) ^ p) ^ n • y) =
      ((X : k[X]) ^ p) ^ n • localOperator P f y := by
  rw [← coordinate_power, ← coordinate_power, map_smul]

theorem localOperator_nil (y : N) : (localOperator P f)^[p] y = 0 := by
  obtain ⟨n, x, e⟩ := clear_power p f y
  have r : Function.Semiconj f P.conn.op (localOperator P f) :=
    fun m => (localOperator_map P f m).symm
  have t : Function.Commute (localOperator P f) (fun z => ((X : k[X]) ^ p) ^ n • z) :=
    localOperator_power P f n
  apply cancel_power p f n
  rw [smul_zero]
  exact (t.iterate_left p y).symm.trans (by
    rw [e, ← r.iterate_right p x, P.nil, map_zero])

theorem localOperator_leibniz (a : k[X]) (y : N) :
    localOperator P f (a • y) = derivative a • y + a • localOperator P f y := by
  obtain ⟨n, x, e⟩ := clear_power p f y
  apply cancel_power p f n
  rw [← localOperator_power, smul_add, smul_comm _ a y, smul_comm _ (derivative a) y,
      smul_comm _ a (localOperator P f y), ← localOperator_power, e, ← map_smul,
      localOperator_map, localOperator_map, P.conn.leibniz, derivative'_apply,
      map_add, map_smul, map_smul]

variable [Module k N] [IsScalarTower k k[X] N]

def localizedConnection : Connection (derivative' (R := k)) N where
  op := (localOperator P f).restrictScalars k
  leibniz := localOperator_leibniz P f

def localizedObject : (upstairs k p).FullSubcategory where
  obj := { carrier := N, conn := localizedConnection P f, nil := localOperator_nil P f }
  property := local_target f

def restriction : HorizontalHom P (localizedObject P f).obj where
  hom := f
  comm x := (localOperator_map P f x).symm

end

omit [NeZero p] in
theorem connection_power (P : Differential k p) (n : ℕ) (x : P.carrier) :
    P.conn.op (((X : k[X]) ^ p) ^ n • x) =
      ((X : k[X]) ^ p) ^ n • P.conn.op x := by
  rw [P.conn.leibniz, derivative'_apply,
    show derivative (((X : k[X]) ^ p) ^ n) = 0 from
      scalars_closed p ⟨_, X ^ n, by
        change expand k p (X ^ n) = _
        rw [map_pow, expand_X]⟩, zero_smul, zero_add]

/-- Horizontality on numerators determines the localized operator. -/
theorem localOperator_unique {P Q : Differential k p} (f : HorizontalHom P Q)
    [IsLocalizedModule (Submonoid.powers (X : k[X])) f.hom] (y : Q.carrier) :
    Q.conn.op y = localOperator P f.hom y := by
  obtain ⟨n, x, e⟩ := clear_power p f.hom y
  apply cancel_power p f.hom n
  rw [← connection_power, ← localOperator_power, e, localOperator_map, f.comm x]

/-- The actual chart module localized at X with its extended p-flat connection. -/
def onPuncture (P : Differential k p) : (upstairs k p).FullSubcategory := by
  letI : Module k (LocalizedModule Sₓ P.carrier) :=
    Module.compHom _ (algebraMap k k[X])
  letI : IsScalarTower k k[X] (LocalizedModule Sₓ P.carrier) :=
    IsScalarTower.of_compHom k k[X] _
  exact localizedObject P (LocalizedModule.mkLinearMap Sₓ P.carrier)

def chartMap (P : Differential k p) : HorizontalHom P (onPuncture P).obj where
  hom := LocalizedModule.mkLinearMap Sₓ P.carrier
  comm x := (localOperator_map P (LocalizedModule.mkLinearMap Sₓ P.carrier) x).symm

theorem chartMap_localization (P : Differential k p) :
    IsLocalizedModule Sₓ (chartMap P).hom :=
  inferInstanceAs (IsLocalizedModule Sₓ (LocalizedModule.mkLinearMap Sₓ P.carrier))

end
end GLCAffineCartier.Punctured
