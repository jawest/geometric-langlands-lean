import GLCStairsRead
import GLCStairsAxis
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.Stairs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m : ℕ}

variable {J : Type u} [SmallCategory J] [IsFiltered J] [CountableCategory J]
open Capped (forgetTime atZero)
variable [SSet.Quasicategory S]

theorem axis_iff (d : shape (J × ℕ) ⟶ S) (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (axis J ≫ d) ((Cocones.restrict (axis J) rfl).app _ x) :=
  criterion (T:=tower J) (cap J) (fun i => normal (J:=J) i) d (axis J) (step_axis (J:=J)) x

variable (d : shape J ⟶ S)

theorem reflect (x : ConeData d 0) (hx : IsColimitVertex (Ladder.Slice.inclusion J ≫ d)
    ((Cocones.restrict (Ladder.Slice.inclusion J) rfl).app _ x)) : IsColimitVertex d x :=
  Capped.restrict_initial d ((axis_iff (forgetTime J ≫ d)
    ((Cocones.restrict (forgetTime J) rfl).app _ x)).mpr hx)

theorem point (v : ConeData (Ladder.Slice.inclusion J ≫ d) 0)
    (hv : IsColimitVertex _ v) :
    ∃ w : ConeData (forgetTime J ≫ d) 0, IsColimitVertex _ w ∧ w.tip = v.tip := by
  let g := forgetTime J ≫ d
  let F := series (T:=tower J) (cap J) (fun i => normal (J:=J) i) g
  have e : inclusion ≫ (Ladder.Slice.inclusion J ≫ d) = F.seq :=
    spine_eq (T:=tower J) (cap J) (fun i=>normal (J:=J) i) g (axis J) (step_axis (J:=J))
  obtain ⟨z,_,a,b⟩ := F.from_ordinal v hv e
  exact ⟨_,a,b⟩

theorem realize (v : ConeData (Ladder.Slice.inclusion J ≫ d) 0)
    (hv : IsColimitVertex _ v) : ∃ x : ConeData d 0, IsColimitVertex d x ∧ x.tip = v.tip := by
  obtain ⟨w,a,b⟩ := point d v hv
  exact ⟨_,Capped.restrict_initial d a,b⟩

end GLCFoundations.Stairs
