import GLCSpencerHomRead
import GLCSpencerHomRestrict

/-! The horizontal Čech differences commute with the signed chart comparison. -/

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
open Sections

def delta0 : Pair k →ₗ[k] HL k :=
  (res k Side.zero).comp (LinearMap.fst _ _ _) -
  (res k Side.infinity).comp (LinearMap.snd _ _ _)

def delta1 : Pair k →ₗ[k] HL k :=
  (res k Side.zero).comp (LinearMap.fst _ _ _) -
  (resY k).comp (LinearMap.snd _ _ _)

theorem compare_zero (g : Pair k) :
    edge k (delta0 k g) = sectionDifference k 0 (functions k g) := by
  apply (overlapCoordinate k).injective
  rw [coord_edge,compare_difference,difference_apply,T_zero,mul_one]
  change readL k (res k Side.zero g.1 - res k Side.infinity g.2) =
    (coordinate k Side.zero (atChart k Side.zero g.1)).toLaurent -
    invert (coordinate k Side.infinity (atChart k Side.infinity g.2)).toLaurent
  rw [map_sub,read_res,read_res,coord,coord]
  rfl

theorem compare_one (g : Pair k) :
    edge k (delta1 k g) = sectionDifference k (-2) (forms k g) := by
  apply (overlapCoordinate k).injective
  rw [coord_edge,compare_difference,difference_apply]
  change readL k (res k Side.zero g.1 - resY k g.2) =
    (coordinate k Side.zero (atChart k Side.zero g.1)).toLaurent -
    invert (coordinate k Side.infinity (atForms k g.2)).toLaurent * T (-2)
  rw [map_sub,read_res,read_resY,coord,coord_neg,map_neg,map_neg,
    neg_mul,neg_mul,mul_comm (T (-2))]
  rfl

theorem commute (g : Pair k) : delta1 k (pairD k g) = dl k (delta0 k g) := by
  apply (edge k).injective
  rw [compare_one,chart_square,edge_square,compare_zero,DeRham.square]

end
end GLCSpencer.Compare
