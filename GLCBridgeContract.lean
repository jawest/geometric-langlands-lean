import GLCBridgeRelative
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open CoherentNerve.Span (clock)
open CoherentNerve.Span.Under (pathFiber baseMap pathMap fixed pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open Straight
open scoped Classical
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
namespace Factor
variable (g : X ⟶ Y)

open CoherentNerve.Span.Under (forgetStart)
variable (y : Y _⦋0⦌)

theorem start_value : endpoint _ 0 ≫ run (pathMap g y) = fixed y _ := by
  rw [run_eval,pathMap,assoc,forgetStart,equalizer.condition]
  rfl

theorem end_value : endpoint _ 1 ≫ run (pathMap g y) = baseMap g y ≫ g := by
  rw [run_eval,pathMap,assoc,baseMap,pullback.condition]

def includePath : pathFiber g y ⟶ total g :=
  lift g (baseMap g y) (run (pathMap g y)) (end_value g y)

theorem include_src : includePath g y ≫ src g = fixed y _ := by
  rw [← end_zero,includePath,lift_film,start_value]

theorem detect {a b : P ⟶ pathFiber g y} (e : a ≫ includePath g y = b ≫ includePath g y) :
    a = b := by
  apply path_ext
  · have h := congrArg (fun u => u ≫ proj g) e
    dsimp only at h
    rw [assoc,assoc,includePath,lift_proj] at h
    exact h
  have h := congrArg (film g) e
  rw [film_pre,film_pre,includePath,lift_film] at h
  rw [run_pre,run_pre]
  exact h

def based (a : P ⟶ total g) (e : a ≫ src g = fixed y _) : P ⟶ pathFiber g y :=
  pairPath g y (a ≫ proj g) (film g a) ((end_zero g a).trans e) (end_one g a)

theorem based_include (a : P ⟶ total g) (e : a ≫ src g = fixed y _) :
    based g y a e ≫ includePath g y = a := by
  apply lift_ext
  · rw [assoc,includePath,lift_proj,based,pairPath_base]
  rw [film_pre,includePath,lift_film,← run_pre,based,pairPath_run]

theorem contracts [SSet.KanComplex X] [SSet.KanComplex Y] (e : EquivMap g) :
    CoherentNerve.Reflection.contracts (pathFiber g y) := by
  obtain ⟨s,H,hs,h0,h1,h⟩ := relative g e (includePath g y)
  rw [include_src] at h h0
  let m := fixed y (𝟙_ SSet) ≫ s
  have em : m ≫ src g = fixed y _ := (assoc _ _ _).trans (by rw [hs,Category.comp_id])
  refine ⟨based g y m em,based g y H h,detect g y ?_,detect g y ?_⟩
  · rw [assoc,assoc,based_include,based_include,h0]
    rfl
  rw [assoc,based_include,h1,Category.id_comp]

end Factor
end GLCFoundations.Spaces.Bridge
