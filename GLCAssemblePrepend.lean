import GLCAssembleSlice

/-! # The relative slice projection lifts non-final horns -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open MonoidalCategory PathExtension EndpointPath
open Cylinder (Left Shrinks slice fiber point sides side side_eq)
variable {M E : SSet.{u}} {p : E ⟶ X} {k : X ⟶ Y} {x : X _⦋0⦌}

variable {i : Fin (n+2)}
open Lifting (Horn)
namespace Lead
variable (w : Horn (D E) i) (z : E _⦋n+1⦌)

def faces : ∀ j : Fin (n+3), j ≠ i.succ → E _⦋n+1⦌ :=
  Fin.cases (fun _ => z) (fun j h => w.face ⟨j,fun e => h (congrArg Fin.succ e)⟩)

def prepend (h : (w.map (drop E)).Matches z) : Fan E i.succ where
  face := faces w z
  overlap := by
    intro a b e ha hb
    induction a using Fin.cases with
    | zero => exact (h ⟨b,fun r => hb (congrArg Fin.succ r)⟩).symm
    | succ a =>
      induction b using Fin.cases with
      | zero => exact (not_le_of_gt a.succ_pos e).elim
      | succ b =>
        have u : a.castSucc ≠ i := fun l => ha (congrArg Fin.succ l)
        have v : b.succ ≠ i := fun l => hb (congrArg Fin.succ l)
        cases n with
        | zero => fin_cases a; fin_cases b; fin_cases i <;> contradiction
        | succ n =>
          have r := w.compat ⟨b.succ,v⟩ ⟨a.castSucc,u⟩ (SimplexCategory.δ a) (SimplexCategory.δ b)
            (SimplexCategory.δ_comp_δ (Fin.succ_le_succ_iff.mp e))
          change (D E).δ a _ = (D E).δ b _ at r
          rw [D_face,D_face] at r
          exact r

variable {u : E _⦋0⦌} (v : Horn (Slice u) i)

theorem recover (h : ((v.map (slice u).ι).map (drop E)).Matches z)
    {a : E _⦋n+2⦌} (e : (prepend (v.map (slice u).ι) z h).Matches a)
    (hi : i < Fin.last _) :
    ∃ l, v.Matches l ∧ (l : Slice u _⦋n+1⦌).val = a ∧ E.δ 0 a = z := by
  have g (j : Lifting.Kept i) : (D E).δ j.val a = (v.face j).val := by
    rw [D_face]
    exact e _ (fun q => j.property (Fin.succ_injective _ q))
  let j : Lifting.Kept i := ⟨Fin.last _,hi.ne'⟩
  have hu : Cylinder.lead (X := E) (t := op ⦋n+1⦌) a = u :=
    (Cylinder.lead_map (X := E) (SimplexCategory.δ j.val).op a).symm.trans
      ((congrArg (Cylinder.lead (X := E)) (g j)).trans (v.face j).property)
  exact ⟨⟨a,hu⟩,fun j => Subtype.ext (g j),rfl,e 0 i.succ_ne_zero.symm⟩
end Lead

theorem out_before [SSet.Quasicategory E] (u : E _⦋0⦌) : BeforeLast (Cylinder.out u) := by
  intro n i hi w z h
  let v := Lead.prepend (w.map (slice u).ι) z h
  obtain ⟨a,e⟩ := v.fill i.succ_pos (Fin.succ_lt_succ_iff.mpr hi)
  obtain ⟨l,t,g,r⟩ := Lead.recover z w h e hi
  exact ⟨l,t,(congrArg (E.δ 0) g).trans r⟩

theorem compare_before (hp : BeforeLast p) (u : E _⦋0⦌) : BeforeLast (compare p u) := by
  intro n i hi w b h
  let z := b.val.1
  have e : ((w.map (slice u).ι).map (drop E)).Matches z :=
    fun j => congrArg ((fst p u).app _) (h j)
  let v := Lead.prepend (w.map (slice u).ι) z e
  have g : (v.map p).Matches b.val.2.val := by
    intro j hj
    induction j using Fin.cases with
    | zero => exact Eq.symm b.property
    | succ j =>
      let k : Lifting.Kept i := ⟨j,fun l => hj (congrArg Fin.succ l)⟩
      have r : (D X).δ j b.val.2.val = p.app _ (w.face k).val :=
        congrArg (fun c : Base p u _⦋n⦌ => c.val.2.val) (h k)
      rw [D_face] at r
      exact r
  obtain ⟨a,ha,l⟩ := relative_fan hp (Fin.succ_lt_succ_iff.mpr hi) v _ g
  obtain ⟨k,r,t,s⟩ := Lead.recover z w e ha hi
  exact ⟨k,r,Subtype.ext (Prod.ext ((congrArg (E.δ 0) t).trans s)
    (Subtype.ext ((congrArg (p.app _) t).trans l)))⟩

end GLCFoundations.CoherentNerve.Cocones.Assembly
