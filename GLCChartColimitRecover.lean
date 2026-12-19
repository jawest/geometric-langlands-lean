import GLCChartColimitCells
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost
variable {F : Type} [Field F] {J : Type}
local notation "N" => LinearPost.nerve F
variable {T : BranchRect.Input J (LinearPost.nerve F)} (p : BranchRect.Steps T)
open BranchRect (Matches node generator)
open CategoryTheory.Limits
open MonoidalCategory

theorem recover : Matches (recovered p).cells (CoherentNerve.triangle p.a p.h)
    (CoherentNerve.triangle p.fork.π p.h) p.bottom :=
  ⟨recover_node p _,recover_node p _,recover_cell p⟩

theorem coincides {w : BranchRect.K J ⟶ mixed N 1}
    (e : Matches w (CoherentNerve.triangle p.a p.h) (CoherentNerve.triangle p.fork.π p.h)
      p.bottom) : (recovered p).cells = w := by
  have h := recover p
  apply BranchRect.detect
  · intro a
    cases a
    · exact h.1.trans e.1.symm
    exact h.2.1.trans e.2.1.symm
  exact fun i => (h.2.2 i).trans (e.2.2 i).symm

theorem recovers_base :
    includeBase J ≫ strictD p = BranchRect.strictFamily p.j :=
  (recovered p).base.symm.trans (BranchRect.strict_base p (recover p)).1

variable {d : BranchRect.K.{1} J ⟶ LinearPost.nerve F}
open PairRect (atTime)

/-- The two comparisons from simultaneous rectification terminate at
the actual strict cocone over the filtered ordinary category. -/
theorem replacement (c : ConeData d 1) :
    ∃ (r : BranchRect.Steps (BranchRect.input c))
      (M : BranchRect.K J ⟶ mixed N 2) (H : BranchRect.K J ⊗ Δ[1] ⟶ mixed N 1),
      M ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = c.cells ∧
      M ≫ apex N 2 = Cocones.fixed _ (PairRect.corner c.tip) ∧
      atTime _ 1 ≫ H = M ≫ reindex N (SimplexCategory.δ (1 : Fin 3)) ∧
      atTime _ 0 ≫ H = (recovered r).cells ∧
      H ≫ apex N 1 = Cocones.fixed _ (edge r.h) ∧
      (N).δ 0 c.tip = CoherentNerve.vertex r.D ∧
      (∀ i, M.app _ (generator i) = r.target i) ∧
      ∀ i, (BranchRect.leg i ▷ (Δ[1] : SSet.{1})) ≫ H = BranchRect.panel (S:=mixed N 1) r.source i := by
  obtain ⟨r,M,H,a,b,m,e,_,v,t,g,_,f⟩ := BranchRect.rectify c
  exact ⟨r,M,H,a,b,m,(coincides r e).symm,v,t,g,f⟩

end GLCFoundations.ChartColimit
