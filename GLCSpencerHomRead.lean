import GLCSpencerHomLocal

/-! Evaluation at the free generator compares the two vertical differentials with the Kähler differentials in the published chart frames. -/

namespace GLCSpencer.Compare
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

open GLCLaurent LaurentPolynomial
open GLC1.ProjectiveLine TwoChart Cech DeRham
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
open Sections KaehlerDifferential
abbrev Pair := HP k × HP k
def pairD : Pair k →ₗ[k] Pair k := (dp k).prodMap (dp k)
def atChart (i : Side.{u}) : HP k ≃ₗ[k] Chart k i :=
  (readP k).trans (chartCoord k i).symm

def atForms : HP k ≃ₗ[k] Chart k Side.infinity :=
  ((readP k).trans (LinearEquiv.neg k)).trans (chartCoord k Side.infinity).symm

def functions : Pair k ≃ₗ[k] Pairs k :=
  (atChart k Side.zero).prodCongr (atChart k Side.infinity)

def forms : Pair k ≃ₗ[k] Pairs k :=
  (atChart k Side.zero).prodCongr (atForms k)

def edge : HL k ≃ₗ[k] Intersection k :=
  (readL k).trans (overlapCoordinate k).symm

theorem coord (i : Side.{u}) (f : HP k) :
    coordinate k i (atChart k i f) = readP k f :=
  (chartCoord k i).apply_symm_apply _

theorem coord_neg (f : HP k) :
    coordinate k Side.infinity (atForms k f) = -readP k f :=
  (chartCoord k Side.infinity).apply_symm_apply _

theorem coord_edge (f : HL k) :
    overlapCoordinate k (edge k f) = readL k f :=
  (overlapCoordinate k).apply_symm_apply _

theorem chart_square (g : Pair k) : forms k (pairD k g) = chartD k (functions k g) := by
  apply Prod.ext
  · apply (coordinate k Side.zero).injective
    change coordinate k Side.zero (atChart k Side.zero (dp k g.1)) =
      coordinate k Side.zero (localD k Side.zero (atChart k Side.zero g.1))
    rw [coord,read_dp,localD_apply,coord]
    exact (polynomialEquiv_D _ _).symm
  · apply (coordinate k Side.infinity).injective
    change coordinate k Side.infinity (atForms k (dp k g.2)) =
      coordinate k Side.infinity (localD k Side.infinity (atChart k Side.infinity g.2))
    rw [coord_neg,read_dp,localD_apply,coord]
    exact congrArg Neg.neg (polynomialEquiv_D k _).symm

theorem frame_deriv (p : L) : Forms.laurentFrame k (D k (L) p) = deriv k p := by
  have e : D k (L) p = Forms.laurentFrame k (D k (L) p) • D k (L) (T 1) := by
    apply (Forms.laurentFrame k).injective
    rw [map_smul,Forms.laurentFrame_dX,smul_eq_mul,mul_one]
  have h := congrArg (deriv k).liftKaehlerDifferential e
  rw [Derivation.liftKaehlerDifferential_comp_D,map_smul,
    Derivation.liftKaehlerDifferential_comp_D,deriv_X,smul_eq_mul,mul_one] at h
  exact h.symm

theorem edge_square (u : HL k) : edge k (dl k u) = overlapD k (edge k u) := by
  apply (overlapCoordinate k).injective
  rw [coord_edge,read_dl,overlapD_apply,coord_edge,frame_deriv]

end
end GLCSpencer.Compare
