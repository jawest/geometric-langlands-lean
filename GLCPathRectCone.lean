import GLCPathRectCompare
import GLCPathRectApex
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PathRect
open scoped Classical LinearPost
open CoherentNerve LinearPost
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}

open CoherentNerve.Cocones
open SSet (yonedaEquiv)

abbrev replacement (T : (LinearPost.nerve k) _⦋2⦌) :=
  strict (strictCone (short12 T) (first T))

theorem long_eq (T : (LinearPost.nerve k) _⦋2⦌) :
    (LinearPost.nerve k).δ 1 (replacement T) = (LinearPost.nerve k).δ 1 T := by
  refine (triangle_faces (first T) (start (short12 T))).2.2.trans ?_
  rw [(edges T).2.1]
  exact edge_arrow _

variable {d : Δ[1] ⟶ LinearPost.nerve k} (c : ConeData d 0)

abbrev newBase := yonedaEquiv.symm (edge (first (Cocones.read c)))

/-- This is a cocone on the replaced base arrow. Its actual apex and
the entire leg from the source of the original arrow are unchanged. -/
def newCone : ConeData (newBase c) 0 :=
  pack (newBase c) (replacement (Cocones.read c)) (by
    unfold newBase
    rw [Equiv.apply_symm_apply,show front 1 0 = SimplexCategory.δ (2 : Fin 3)
      from by ext i : 3; fin_cases i <;> rfl]
    exact (triangle_faces _ _).1)

theorem new_read : Cocones.read (newCone c) = replacement (Cocones.read c) :=
  read_pack (n:=0) _ _ _

theorem new_tip : (newCone c).tip = c.tip := by
  rw [← read_tip,← read_tip,new_read,show Cocones.back 1 0 =
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)
    from by ext i : 3;fin_cases i;rfl,op_comp,FunctorToTypes.map_comp_apply,
    FunctorToTypes.map_comp_apply]
  exact congrArg ((LinearPost.nerve k).δ 0) (long_eq (Cocones.read c))

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable (A : Ch k) {D : Δ[1] ⟶ ambient k} (x : ConeData D 0)

abbrev image := (LinearPost.lift A D).app (op ⦋0⦌) x

/-- The replacement of an actual lifted cone vertex, including its
comparison after passage back to the original space-valued functor. -/
theorem lifted :
    let y := image A x
    let T := Cocones.read y
    let H := prism T ≫ toKan k
    (newCone y).tip = (toModules A).app _ x.tip ∧
    time 0 ≫ H = yonedaEquiv.symm (Cocones.read (newCone y)) ≫ toKan k ∧
    time 1 ≫ H = yonedaEquiv.symm (Cocones.read x) ≫ Spaces.toSpaces A ∧
    vertical 1 ≫ prism T = yonedaEquiv.symm (edge (proj (short12 T))) ∧
    IsIso (gen (proj (short12 T))) := by
  dsimp only
  refine ⟨new_tip _,?_,?_,middle_equivalence _⟩
  · rw [← assoc,(endpoints _).1,new_read]
  rw [← assoc,(endpoints _).2,← forget_eq A,← assoc]
  suffices e : yonedaEquiv.symm (Cocones.read (image A x)) =
      yonedaEquiv.symm (Cocones.read x) ≫ toModules A from congrArg (fun d => d ≫ toKan k) e
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_comp]
  refine Eq.trans ?_ (congrArg ((toModules A).app (op (block 1 0)))
    ((SSet.yonedaEquiv (X := ambient k) (n := block 1 0)).apply_symm_apply (Cocones.read x)).symm)
  change SSet.yonedaEquiv (x.cells ≫ Spaces.applyMixed (toModules A) 0) = _
  exact SSet.yonedaEquiv_comp x.cells (Spaces.applyMixed (toModules A) 0)

end GLCFoundations.PathRect
