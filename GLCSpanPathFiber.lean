import GLCSpanSubdivision

/-! # Standard endpoint-path pullback at an arbitrary cocone -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


open EndpointPath PathExtension
variable {X Y U V' : SSet.{u}} (q : X ⟶ Y) (d : Y _⦋0⦌)

def fixed (U : SSet.{u}) : U ⟶ Y where
  app j _ := Y.map (collapse j.unop.len).op d
  naturality i j θ := by
    funext a
    exact FunctorToTypes.map_comp_apply Y (collapse i.unop.len).op θ d

abbrev startPaths := equalizer (eval Y 0) (fixed d (path Y))
abbrev forgetStart : startPaths d ⟶ path Y := equalizer.ι _ _
abbrev finalValue := forgetStart d ≫ eval Y 1
abbrev pathFiber := pullback q (finalValue d)
abbrev baseMap : pathFiber q d ⟶ X := pullback.fst _ _
abbrev pathMap : pathFiber q d ⟶ path Y := pullback.snd _ _ ≫ forgetStart d

def pairPath (z : U ⟶ X) (h : U ⊗ I ⟶ Y)
    (h0 : endpoint U 0 ≫ h = fixed d U) (h1 : endpoint U 1 ≫ h = z ≫ q) :
    U ⟶ pathFiber q d :=
  pullback.lift z (equalizer.lift (transpose h) (by
    rw [← run_eval,run_transpose,h0]; rfl)) (by
    rw [finalValue,← Category.assoc,equalizer.lift_ι,← run_eval,run_transpose,h1])

theorem pairPath_base (z : U ⟶ X) (h : U ⊗ I ⟶ Y)
    (h0 : endpoint U 0 ≫ h = fixed d U) (h1 : endpoint U 1 ≫ h = z ≫ q) :
    pairPath q d z h h0 h1 ≫ baseMap q d = z :=
  pullback.lift_fst _ _ _

theorem pairPath_run (z : U ⟶ X) (h : U ⊗ I ⟶ Y)
    (h0 : endpoint U 0 ≫ h = fixed d U) (h1 : endpoint U 1 ≫ h = z ≫ q) :
    run (pairPath q d z h h0 h1 ≫ pathMap q d) = h := by
  rw [pairPath,pathMap,← Category.assoc,pullback.lift_snd,equalizer.lift_ι,run_transpose]

theorem path_ext {a b : U ⟶ pathFiber q d}
    (h : a ≫ baseMap q d = b ≫ baseMap q d)
    (p : run (a ≫ pathMap q d) = run (b ≫ pathMap q d)) : a = b := by
  apply pullback.hom_ext h
  apply (cancel_mono (forgetStart d)).mp
  rw [Category.assoc,Category.assoc]
  exact run_injective p

end GLCFoundations.CoherentNerve.Span.Under
