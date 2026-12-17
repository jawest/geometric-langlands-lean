import GLCBridgeFactor

/-! A homotopy over a fixed base. Lift a square whose sides are the trial homotopy and the section applied to its projection. -/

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

variable [SSet.KanComplex X] [SSet.KanComplex Y]

theorem relative (e : EquivMap g) (a : P ⟶ total g) :
    ∃ (s : Y ⟶ total g) (H : P ⊗ I ⟶ total g),
      s ≫ src g = 𝟙 _ ∧ endpoint _ 0 ≫ H = (a ≫ src g) ≫ s ∧
      endpoint _ 1 ≫ H = a ∧ H ≫ src g = fst P ≫ a ≫ src g := by
  obtain ⟨r,hr,l,h0,h1⟩ := e
  let s := lift g r l h1
  have hs : s ≫ src g = 𝟙 _ := by
    unfold s
    rw [← end_zero,lift_film,h0]
  have h : Straight.Hom (a ≫ src g) ((a ≫ proj g) ≫ g) :=
    ⟨film g a,end_zero g a,end_one g a⟩
  have e : Straight.Hom (((a ≫ src g) ≫ s) ≫ proj g) (a ≫ proj g) := by
    unfold s
    rw [assoc,lift_proj]
    exact (h.post r).trans (hr.pre (a ≫ proj g)).symm
  obtain ⟨k,k0,k1⟩ := lift_hom g _ _ e
  let w := k ≫ src g
  let v : (P ⊗ I) ⊗ I ⟶ Y := {
    app t z := w.app t (z.1.1,z.2)
    naturality _ _ φ := funext fun z => congrFun (w.naturality φ) (z.1.1,z.2) }
  let m : Fin 2 → (P ⊗ I ⟶ total g) := ![w ≫ s,k]
  let b := fst P ≫ (a ≫ src g) ≫ s
  have hh (i) : m i ≫ src g = w := by
    fin_cases i
    · exact (assoc w s _).trans (by rw [hs,Category.comp_id])
    rfl
  have hi (i) : endpoint P 0 ≫ m i = endpoint P i ≫ b := by
    fin_cases i
    · change endpoint P 0 ≫ (k ≫ src g) ≫ s = (a ≫ src g) ≫ s
      rw [← assoc,← assoc,k0,assoc (a ≫ src g),hs,Category.comp_id]
    exact k0
  have hw : endpoint _ 0 ≫ w = a ≫ src g := by
    unfold w
    rw [← assoc,k0,assoc (a ≫ src g),hs,Category.comp_id]
  obtain ⟨H,rH,eH⟩ := FieldStages.Weights.Transport.film (left g) v b m
    (by
      intro t x i
      have hb : b ≫ src g = fst P ≫ a ≫ src g := by
        unfold b
        rw [assoc,assoc (a ≫ src g),hs,Category.comp_id]
      exact (congrFun (NatTrans.congr_app hb t) (x,i)).trans
        (congrFun (NatTrans.congr_app hw t) x).symm)
    (fun j t x i => congrFun (NatTrans.congr_app (hh j) t) (x,i))
    (fun j t x => congrFun (NatTrans.congr_app (hi j) t) x)
  have he (i) : endpoint P i ≫ H = endpoint P 1 ≫ m i :=
    NatTrans.ext (funext fun t => funext (eH i t))
  refine ⟨s,H,hs,?_,(he 1).trans k1,?_⟩
  · refine (he 0).trans ?_
    change endpoint P 1 ≫ (k ≫ src g) ≫ s = _
    rw [← assoc,← assoc,k1]
  apply NatTrans.ext
  funext t x
  exact (rH t x.1 x.2).trans
    (congrFun (NatTrans.congr_app (congrArg (fun h => h ≫ src g) k1) t) x.1)

end Factor
end GLCFoundations.Spaces.Bridge
