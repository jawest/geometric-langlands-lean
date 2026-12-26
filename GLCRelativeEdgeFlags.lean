import GLCRightRetraction
import GLCFiberRight
import GLCFilteredNormalized

/-! Peak sampling already gives every right edge. No surjectivity
on higher simplices is needed for the based loop comparison. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

open CoherentNerve.Corner
private theorem stairs_cut {m : ℕ}
    (a : (Right.leg (first.{u} 1)) _⦋m⦌) :
    (Right.leg (first 1)).map (cut a).op (stairs 1) = a := by
  apply flags_ext
  intro r
  change {x | x ≤ old (act.{u} (cut a) (ULift.up r)) ∨ x = endPt 1} = (a.obj r).I
  ext x
  change (x ≤ old (act.{u} (cut a) (ULift.up r)) ∨ x = endPt 1) ↔ _
  obtain ⟨y,rfl⟩|rfl := casesPt x
  · constructor
    · rintro (e|e)
      · by_cases h : y = act.{u} (cut a) (ULift.up r)
        · rw [h]
          exact cut_mem a _
        have z : y = first 1 := by
          apply ULift.ext
          have ne : y.down ≠ (act.{u} (cut a) (ULift.up r)).down :=
            fun w => h (ULift.ext _ _ w)
          have le : y.down ≤ (act.{u} (cut a) (ULift.up r)).down := e
          change y.down = (0 : Fin 2)
          apply Fin.ext
          change y.down.val = 0
          omega
        rw [z]
        exact (a.obj r).left
      exact (old_ne _ e).elim
    intro e
    exact Or.inl (show y ≤ act.{u} (cut a) (ULift.up r) from le_cut a _ e)
  exact iff_of_true (Or.inr rfl) (a.obj r).right

theorem edgeOnto (K : SSet.{u}) : Function.Surjective ((embed K).app (op ⦋1⦌)) := by
  intro z
  let x := (z.maps (first 1)).app _ (stairs 1)
  let w := (embed K).app (op ⦋1⦌) x
  have first_eq (t : SimplexCategoryᵒᵖ) (a : (Right.leg (first.{u} 1)).obj t) :
      (w.maps (first 1)).app t a = (z.maps (first 1)).app t a := by
    have h := congrFun ((z.maps (first 1)).naturality (cut a).op) (stairs 1)
    change (z.maps (first 1)).app t ((Right.leg (first 1)).map (cut a).op (stairs 1)) =
      K.map (cut a).op x at h
    rw [stairs_cut (m:=t.unop.len) a] at h
    exact h.symm
  refine ⟨x,Family.ext ?_⟩
  funext i
  apply NatTrans.ext
  funext t a
  let p : pt (old (first 1)) ⟶ pt (old i) :=
    { I := Set.Icc (old (first 1)) (old i)
      left := ⟨le_rfl,Fin.zero_le _⟩
      right := ⟨Fin.zero_le _,le_rfl⟩
      left_le := fun _ h => h.1
      le_right := fun _ h => h.2 }
  let b : (paths (old (first 1)) (old i)).obj t := (CategoryTheory.Functor.const _).obj p
  exact (w.prepend _ _ _ b a).symm.trans
    ((first_eq t (Right.join b a)).trans (z.prepend _ _ _ b a))

abbrev R (A X : Ch k) := rightMaps k X A
abbrev M (A X : Ch k) := mappingModule k A X
abbrev put (n : ℕ) (x : (M A X) _⦋n⦌) : (R A X) _⦋n⦌ :=
  (intoRight k A X).app _ (ULift.up x)
abbrev get (n : ℕ) (x : (R A X) _⦋n⦌) : (M A X) _⦋n⦌ :=
  ((fromRight k A X).app _ x).down

theorem get_put (n : ℕ) (x : (M A X) _⦋n⦌) : get n (put n x) = x :=
  congrArg ULift.down (intoRight_apply k A X n (ULift.up x))

theorem put_get_edge (x : (R A X) _⦋1⦌) : put 1 (get 1 x) = x := by
  obtain ⟨v,e⟩ := edgeOnto (SimplicialModule.underlying (M A X))
    (((rightIso k X A).hom.app (op ⦋1⦌) x).down)
  have a : put 1 v = x := by
    have b := congrArg ((rightIso k X A).inv.app (op ⦋1⦌))
      (show (ULift.up ((embed _).app (op ⦋1⦌) v)) = (rightIso k X A).hom.app _ x from ULift.ext _ _ e)
    exact b.trans (congrFun (NatTrans.congr_app (rightIso k X A).hom_inv_id _) x)
  rw [← a,get_put]

end GLCFoundations.FilteredField.RightLoop
