import GLCSpacesReverse
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open CoherentNerve.Cones (revMap)

def opposite (A : X.Subcomplex) : (reverse X).Subcomplex where
  obj t := A.obj t
  map φ _ h := A.map (Cylinder.revMap φ) h

def flip (h : X ⊗ I ⟶ Y) : reverse X ⊗ I ⟶ reverse Y where
  app t x := h.app t (x.1,revTime x.2)
  naturality := by
    intro t s φ
    funext x
    change h.app s (_,revTime (I.map φ x.2)) = _
    rw [revTime_map]
    exact congrFun (h.naturality (Cylinder.revMap φ)) (x.1,revTime x.2)

def unflip (h : reverse X ⊗ I ⟶ reverse Y) : X ⊗ I ⟶ Y :=
  (CoherentNerve.Reflection.unreverse X).inv ▷ I ≫ flip h ≫
    (CoherentNerve.Reflection.unreverse Y).hom

variable (A : X.Subcomplex) [SSet.KanComplex Y]

/-- Extend a homotopy given its initial value and its restriction to A. -/
theorem forward (f : X ⟶ Y) (g : (A : SSet) ⊗ I ⟶ Y)
    (e : ∀ t (x : A.obj t), g.app t (x,clock t 0) = f.app t x.val) :
    ∃ H : X ⊗ I ⟶ Y, (∀ t x, H.app t (x,clock t 0) = f.app t x) ∧
      ∀ t (x : A.obj t) i, H.app t (x.val,i) = g.app t (x,i) := by
  let p : Y ⟶ 𝟙_ SSet := {app := fun _ _ => PUnit.unit, naturality := fun _ _ _ => rfl}
  have hp : Cylinder.Left p := by
    intro n i a d _
    obtain ⟨w,hw⟩ := SSet.KanComplex.hornFilling a
    exact ⟨w,hw.symm,NatTrans.ext (funext (fun _ => funext (fun _ => Subsingleton.elim (α := PUnit.{u+1}) _ _)))⟩
  obtain ⟨H,_,q,r⟩ := Cylinder.lift hp A ((show X ⊗ I ⟶ 𝟙_ SSet from
    {app := fun _ _ => PUnit.unit, naturality := fun _ _ _ => rfl}))
    f g (fun _ _ => rfl) (fun _ _ _ => rfl) e
  exact ⟨H,q,r⟩

/-- The same relative lifting, now with the final value given. -/
theorem backward (f : X ⟶ Y) (g : (A : SSet) ⊗ I ⟶ Y)
    (e : ∀ t (x : A.obj t), g.app t (x,clock t 1) = f.app t x.val) :
    ∃ H : X ⊗ I ⟶ Y, (∀ t x, H.app t (x,clock t 1) = f.app t x) ∧
      ∀ t (x : A.obj t) i, H.app t (x.val,i) = g.app t (x,i) := by
  letI := reverse_kan Y
  obtain ⟨H,q,r⟩ := forward (opposite A) (revMap f) (flip g) e
  refine ⟨unflip H,fun t x => q t x,fun t x i => ?_⟩
  refine (r t x (revTime i)).trans ?_
  exact congrArg (fun j => g.app t (x,j)) (reflect_twice i)

end GLCFoundations.Spaces
