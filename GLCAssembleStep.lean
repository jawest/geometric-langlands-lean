import GLCAssemblePrepend

/-! # The last-vertex fiber extension property persists under slicing -/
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


theorem Covers.extends_at (hp : Covers p) (x : X _⦋0⦌) : Extends p x := by
  intro M A a ha
  let v : Part p (constant M x) := {
    dom := A
    val := fun z h => a.app _ ⟨z,h⟩
    nat := fun _ _ h => congrFun (a.naturality _) ⟨_,h⟩
    lies := fun _ h => ha _ ⟨_,h⟩ }
  obtain ⟨s,e,t⟩ := v.extend (hp.solves _)
  exact ⟨s,fun i z => congrFun (NatTrans.congr_app e _) z,fun i z => t i z.val z.property⟩

theorem snd_extends {u : E _⦋0⦌} (z : Slice (p.app _ u) _⦋0⦌)
    (h : Extends p ((Cylinder.out _).app _ z)) :
    Extends (snd p u) z := by
  intro M A a ha
  have e : Over p ((Cylinder.out _).app _ z) (a ≫ fst p u) := by
    intro t w
    have q : p.app t (a.app t w).val.1 = (Cylinder.out _).app _ (a.app t w).val.2 :=
      (a.app t w).property
    exact q.trans ((congrArg ((Cylinder.out _).app t) (ha t w)).trans (point_map _ _ _))
  obtain ⟨f,hf,k⟩ := h _ _ e
  let g : M ⟶ Base p u := {
    app t w := ⟨(f.app t w,point z t),(hf t w).trans (point_map (Cylinder.out _) z t).symm⟩
    naturality := by
      intro t s φ
      funext w
      exact Subtype.ext (Prod.ext (congrFun (f.naturality φ) w)
        (congrFun ((constant M z).naturality φ) w)) }
  exact ⟨g,fun _ _ => rfl,fun t w => Subtype.ext (Prod.ext (k t w) (ha t w).symm)⟩

theorem step (hp : BeforeLast p) {u : E _⦋0⦌} (z : Base p u _⦋0⦌)
    (h : Extends p ((Cylinder.out _).app _ z.val.2)) : Extends (compare p u) z :=
  correct (left_of_before (compare_before hp u)) ((compare_covers p u hp).extends_at _)
    (snd_extends z.val.2 h)

abbrev last (x : X _⦋n⦌) := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x

theorem last_map (p : E ⟶ X) (z : E _⦋n⦌) : last (p.app _ z) = p.app _ (last z) :=
  (FunctorToTypes.naturality _ _ p _ _).symm

theorem last_tail (z : X _⦋n+1⦌) : last (X.δ 0 z) = last z := by
  change X.map _ (X.map _ _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  apply congrArg (fun f : ⦋0⦌ ⟶ ⦋n+1⦌ => X.map f.op z)
  ext j : 3
  exact congrFun Fin.succAbove_zero _

theorem last_base {u : E _⦋0⦌} (z : Base p u _⦋n⦌) :
    (Cylinder.out _).app _ (last z).val.2 = last (X := X) (n := n+1) z.val.2.val :=
  (last_map (Cylinder.out _) z.val.2).symm.trans (last_tail _)

end GLCFoundations.CoherentNerve.Cocones.Assembly
