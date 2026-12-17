import GLCProjectiveCartierDirectData
import GLCAffineCartierCovariance

/-! Differentiate ordinary tilde sections before applying any direct
image. Check the two overlap identities by clearing p-th powers. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Direct Polynomial
open GLCAffineTildeUnit GLCAffineTildeHomUnique

section
variable {R : Type u} [CommRing R] {p : ℕ} [NeZero p] (D : Operator R p R)

private theorem germ (q : PrimeSpectrum.Top R) (x : Tilde.Localizations (ModuleCat.of R R) q) :
    atPrime q (D.value q.asIdeal.primeCompl (LocalizedModule.mkLinearMap _ R) x) =
      D.value q.asIdeal.primeCompl (Algebra.linearMap R (Localization.AtPrime q.asIdeal))
        (atPrime q x) := by
  let S := q.asIdeal.primeCompl
  let g := Algebra.linearMap R (Localization.AtPrime q.asIdeal)
  obtain ⟨t, m, h⟩ := Operator.clear S (LocalizedModule.mkLinearMap S R) p x
  have h' : (t : R) ^ p • atPrime q x = g m := by
    rw [← map_smul, h]
    exact atPrime_numerator q m
  apply Operator.cancel (p := p) S g t
  rw [← map_smul, D.cleared S _ t m h, D.cleared S g t m h']
  exact atPrime_numerator q _

theorem unit_action (U : (Spec (CommRingCat.of R)).Opens)
    (x : Sec (tilde (ModuleCat.of R R)) U) :
    (sheafIso (R := R)).hom.val.app (op U) ((action (ModuleCat.of R R) D).app U x) =
      derive D U ((sheafIso (R := R)).hom.val.app (op U) x) :=
  Subtype.ext (funext fun q => germ D q.1 (x.1 q))
end

variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "a₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (expand k p)))
local notation "b₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (stretch k p)))
variable [CharP k p] [NeZero p]

def onChart (i : Side.{u}) : SectionOp (ordinary k[X]).sheaf :=
  action (ModuleCat.of k[X] k[X]) (chartOperator k p i)

def onCommon : SectionOp (ordinary L₀).sheaf :=
  action (ModuleCat.of L₀ L₀) (overlapOperator k p)

private theorem ordinary_res (t : k[X]) (i : Side.{u}) (m : k[X]) :
    ((downstairs k t).restrict i).val.app (op ⊤) (numerator (ModuleCat.of k[X] k[X]) ⊤ m) =
      numerator (ModuleCat.of L₀ L₀) ⊤ (Forms.chartRing k i (m * t)) :=
  Frame.edge_section _ (U := (downstairs k t).chart) (T := (downstairs k t).common)
    ((downstairs k t).res i) m

theorem onChart_res (i : Side.{u}) (U : (A).Opens) (x : Sec (ordinary k[X]).sheaf U) :
    ((downstairs k X).restrict i).val.app (op U) ((onChart k p i).app U x) =
      (onCommon k p).app ((j i) ⁻¹ᵁ U)
        (((downstairs k 1).restrict i).val.app (op U) x) := by
  refine numerator_square (p := p) (ModuleCat.of k[X] k[X]) (onChart k p i)
    ((onCommon k p).direct (j i)) ((downstairs k 1).restrict i)
    ((downstairs k X).restrict i) (action_power (ModuleCat.of k[X] k[X]) (chartOperator k p i))
    (direct_power (action_power (ModuleCat.of L₀ L₀) (overlapOperator k p)) (Forms.chartRing k i).toRingHom) ?_ U x
  intro m
  let f : k[X] := m
  rw [onChart, action_numerator]
  refine (ordinary_res k X i (affineD k i f)).trans ?_
  refine Eq.trans ?_ (congrArg ((onCommon k p).app ⊤) (ordinary_res k 1 i f).symm)
  rw [mul_one, affine_square]
  exact (action_numerator (ModuleCat.of L₀ L₀) (overlapOperator k p) ⊤
    (Forms.chartRing k i f)).symm

end
end GLC1.ProjectiveLine.Cartier.Global
