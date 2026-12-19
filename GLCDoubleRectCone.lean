import GLCDoubleRectCompare
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.DoubleRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open CoherentNerve.Cocones

/-- Choose the inner fillers once for a given input. No uniqueness
or functoriality of this choice is needed. -/
def panels (T : (LinearPost.nerve k) _⦋3⦌) : Panels T := Classical.choice (assemble T)

variable {d : Δ[2] ⟶ LinearPost.nerve k} (c : ConeData d 0)

abbrev diagram := (panels (Cocones.read c)).strictDiagram

abbrev baseMap : Δ[2] ⟶ LinearPost.nerve k :=
  SSet.yonedaEquiv.symm ((LinearPost.nerve k).map (front 2 0).op (strict (diagram c)))

def cone : ConeData (baseMap c) 0 :=
  pack (baseMap c) (strict (diagram c)) (by unfold baseMap; rw [Equiv.apply_symm_apply])

theorem read_cone : Cocones.read (cone c) = strict (diagram c) := read_pack (n:=0) _ _ _

theorem tip : (cone c).tip = c.tip := by
  have e : Cocones.back 2 0 = SimplexCategory.δ (0 : Fin 2) ≫ span03 := by
    ext i : 3; fin_cases i; rfl
  rw [← read_tip,← read_tip,read_cone,e,op_comp,FunctorToTypes.map_comp_apply,
    FunctorToTypes.map_comp_apply]
  exact congrArg ((LinearPost.nerve k).δ 0) (panels (Cocones.read c)).strict_long

theorem whole :
    let H := (panels (Cocones.read c)).compare
    atTime 0 ≫ H = SSet.yonedaEquiv.symm (Cocones.read (cone c)) ∧
    atTime 1 ≫ H = SSet.yonedaEquiv.symm (Cocones.read c) ∧
    rim ≫ H = forgetTime ≫ SSet.stdSimplex.map span03 ≫ SSet.yonedaEquiv.symm (Cocones.read (p := 2) (n := 0) c) := by
  rw [read_cone]
  let p := panels (Cocones.read c)
  exact ⟨p.endpoints.1,p.endpoints.2,p.fixed⟩

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable (A : Ch k) {D : Δ[2] ⟶ ambient k} (x : ConeData D 0)

abbrev mapped := (LinearPost.lift A D).app (op ⦋0⦌) x

theorem read_mapped :
    Cocones.read (mapped A x) = (toModules A).app _ (Cocones.read x) :=
  SSet.yonedaEquiv_comp x.cells (Spaces.applyMixed (toModules A) 0)

/-- Apply to the original join-defined cocone, including its apex,
and compare the two entire diagrams after forgetting linear structure. -/
theorem lifted :
    let y := mapped A x
    let H := (panels (Cocones.read y)).compare ≫ toKan k
    (cone y).tip = (toModules A).app _ x.tip ∧
    atTime 0 ≫ H = SSet.yonedaEquiv.symm (Cocones.read (cone y)) ≫ toKan k ∧
    atTime 1 ≫ H = SSet.yonedaEquiv.symm (Cocones.read x) ≫ Spaces.toSpaces A := by
  dsimp only
  refine ⟨tip _,?_,?_⟩
  · rw [← assoc]
    exact congrArg (fun f => f ≫ toKan k) (whole (mapped A x)).1
  rw [← assoc,← forget_eq A,← assoc]
  apply congrArg (fun f => f ≫ toKan k)
  refine (whole (mapped A x)).2.1.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_comp]
  exact (read_mapped A x).trans (congrArg ((toModules A).app (op (block 2 0)))
    ((SSet.yonedaEquiv (X := ambient k) (n := block 2 0)).apply_symm_apply (Cocones.read x)).symm)

end GLCFoundations.DoubleRect
