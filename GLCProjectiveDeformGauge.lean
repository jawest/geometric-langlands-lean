import GLCProjectiveLineDeRhamGroups

/-! First-order transition and connection data for a framed two-chart description, retaining all changes of frame. The convention is e₀ = (1 + εu)e∞. The infinity form uses the frame −dY. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

/-- In order, the two connection perturbations and the transition perturbation. -/
abbrev Variations := Pairs k × Intersection k

/-- Changing both frames by 1 + εg adds dg to the two connection forms
and g₀ − g∞ to the transition. -/
def gauge : Pairs k →ₗ[k] Variations k :=
  (chartD k).prod (sectionDifference k 0)

/-- In the common frame the horizontal transition equation is α₀ − α∞ = du. -/
def defect : Variations k →ₗ[k] Intersection k :=
  (sectionDifference k (-2)).comp (LinearMap.fst _ _ _) -
    (overlapD k).comp (LinearMap.snd _ _ _)

theorem gauge_apply (g : Pairs k) :
    gauge k g = ((localD k Side.zero g.1,localD k Side.infinity g.2),
      sectionDifference k 0 g) := rfl

theorem horizontal (s : Variations k) :
    defect k s = 0 ↔ sectionDifference k (-2) s.1 = overlapD k s.2 :=
  sub_eq_zero

theorem defect_gauge (g : Pairs k) : defect k (gauge k g) = 0 :=
  (horizontal k _).mpr (DeRham.square k g)

theorem frame_invariant (s : Variations k) (g : Pairs k) :
    defect k (s + gauge k g) = defect k s := by
  rw [map_add,defect_gauge,add_zero]

theorem constant_gauge (a : k) : gauge k (diagonal k a) = 0 := by
  have h := diagonal_closed k a
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- This packages degrees −1, 0, 1 before the cochain shift [1].
The two minus signs cancel the sign of the shift. -/
def presentation : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (-gauge k)) (ModuleCat.ofHom (-defect k)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change -(defect k (-(gauge k g))) = 0
    rw [map_neg,neg_neg,defect_gauge])

def reorder : Variations k ≃ₗ[k] Middle k :=
  (LinearEquiv.prodComm k (Pairs k) (Intersection k)).trans (LinearEquiv.neg (R := k) (M := Middle k))

theorem reorder_apply (s : Variations k) :
    reorder k s = (-s.2,-s.1) := rfl

def toTotal : presentation k ≅ total k :=
  ShortComplex.isoMk (Iso.refl _) (reorder k).toModuleIso (Iso.refl _)
    (by
      symm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change reorder k (-(gauge k x)) = dZero k x
      rw [map_neg,reorder_apply]
      exact Prod.ext (neg_neg _) (neg_neg _))
    (by
      symm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change -(defect k s) = dOne k (reorder k s)
      rw [dOne_apply,reorder_apply]
      change -(sectionDifference k (-2) s.1 - overlapD k s.2) =
        sectionDifference k (-2) (-s.1) - overlapD k (-s.2)
      rw [map_neg,map_neg,neg_sub_neg,neg_sub])

end
end GLC1.ProjectiveLine.Linearized
