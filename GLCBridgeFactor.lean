import GLCBridgeNatural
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

abbrev total := pullback g (EndpointPath.eval Y 1)
abbrev proj : total g ⟶ X := pullback.fst _ _
abbrev path : total g ⟶ EndpointPath.path Y := pullback.snd _ _
abbrev src : total g ⟶ Y := path g ≫ EndpointPath.eval Y 0
abbrev film (a : P ⟶ total g) := run (a ≫ path g)

theorem end_one (a : P ⟶ total g) : endpoint P 1 ≫ film g a = (a ≫ proj g) ≫ g := by
  rw [film,run_eval,assoc,proj,assoc,pullback.condition]

theorem end_zero (a : P ⟶ total g) : endpoint P 0 ≫ film g a = a ≫ src g := by
  rw [film,run_eval,assoc]

def lift (a : P ⟶ X) (h : P ⊗ I ⟶ Y) (e : endpoint P 1 ≫ h = a ≫ g) : P ⟶ total g :=
  pullback.lift a (transpose h) (by rw [← run_eval,run_transpose,e])

theorem lift_proj (a : P ⟶ X) (h : P ⊗ I ⟶ Y) (e : endpoint P 1 ≫ h = a ≫ g) :
    lift g a h e ≫ proj g = a := pullback.lift_fst _ _ _

theorem lift_film (a : P ⟶ X) (h : P ⊗ I ⟶ Y) (e : endpoint P 1 ≫ h = a ≫ g) :
    film g (lift g a h e) = h := by
  rw [film,path,lift,pullback.lift_snd,run_transpose]

theorem lift_ext {a b : P ⟶ total g} (e : a ≫ proj g = b ≫ proj g)
    (h : film g a = film g b) : a = b := pullback.hom_ext e (run_injective h)

theorem film_pre (a : P ⟶ total g) (b : Q ⟶ P) :
    film g (b ≫ a) = b ▷ I ≫ film g a := by rw [film,assoc,run_pre,film]

theorem left [SSet.KanComplex X] [SSet.KanComplex Y] : Cylinder.Left (src g) := by
  intro n i a d e
  obtain ⟨u,hu⟩ := SSet.KanComplex.hornFilling (a ≫ proj g)
  let b : Fin 2 → (Δ[n+1] ⟶ Y) := ![d,u ≫ g]
  obtain ⟨w,hw,ew⟩ := extend_paths i.castSucc (film g a) b (by
    intro j
    fin_cases j
    · exact (end_zero g a).trans e
    exact (end_one g a).trans (by rw [hu,assoc];rfl))
  refine ⟨lift g u w (ew 1),lift_ext g ?_ ?_,?_⟩
  · rw [assoc,lift_proj,← hu]
  · rw [film_pre,lift_film,hw]
  rw [← end_zero,lift_film]
  exact ew 0

theorem lift_hom [SSet.KanComplex Y] (a b : P ⟶ total g)
    (h : Straight.Hom (a ≫ proj g) (b ≫ proj g)) : Straight.Hom a b := by
  obtain ⟨k,e0,e1⟩ := h
  let m : Fin 2 → (P ⟶ total g) := ![a,b]
  have e (i) : endpoint _ i ≫ k = m i ≫ proj g := by fin_cases i; exact e0; exact e1
  have h : endpoint _ 1 ≫ film g (ends m) = (Rim P).ι ≫ k ≫ g := by
    rw [end_one,← assoc (Rim P).ι]
    congr 1
    apply side_ext
    intro i
    rw [← assoc,side_ends,← assoc]
    exact (e i).symm
  obtain ⟨w,hw,ew⟩ := backward (Rim P) (k ≫ g) (film g (ends m))
    (fun t x => congrFun (NatTrans.congr_app h t) x)
  let H := lift g k w (NatTrans.ext (funext fun t => funext (hw t)))
  have Hm : (Rim P).ι ≫ H = ends m := by
    unfold H
    apply lift_ext
    · rw [assoc,lift_proj]
      apply side_ext
      intro i
      rw [← assoc,← assoc,side_ends]
      exact e i
    rw [film_pre,lift_film]
    exact NatTrans.ext (funext fun t => funext fun x => ew t x.1 x.2)
  have he (i) : endpoint P i ≫ H = m i :=
    (congrArg (fun u => side P i ≫ u) Hm).trans (side_ends m i)
  exact ⟨H,he 0,he 1⟩

end Factor
end GLCFoundations.Spaces.Bridge
