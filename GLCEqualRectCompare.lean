import GLCEqualRectTarget
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open PairRect (K atTime detect generator)
local notation "N" => LinearPost.nerve k
namespace Steps
variable {d : Shape (LinearPost.nerve k)} (p : Steps (read d))

theorem fits (M : Shape N) (q : read M = p.middle) :
    Fits (S:=mixed N 1) p.source := by
  intro b a
  have e (i : Bool) : (mixed N 1).δ (1 : Fin 3) (p.source i) = read M i :=
    (wide 1 _).trans ((p.s1 i).trans (congrFun q.symm i))
  constructor
  · exact (wide 0 _).trans ((p.s0 b).trans ((p.s0 a).symm.trans (wide 0 _).symm))
  rw [e,e]
  exact PairRect.common M b a 1

/-- Global comparison on both successive branches. The second
insertion is relative to the entire edge C'→D. -/
theorem comparisons :
    ∃ (F : K ⟶ mixed N 2) (H : K ⊗ Δ[1] ⟶ mixed N 1),
      F ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = d ∧
      atTime _ 1 ≫ H = F ≫ reindex N (SimplexCategory.δ (1 : Fin 3)) ∧
      read (atTime _ 0 ≫ H) = p.bottom ∧
      (∀ b, F.app _ (generator b) = p.target b) ∧
      ∀ b, (PairRect.leg b ▷ (Δ[1] : SSet.{u+1})) ≫ H =
        foldPanel (S:=mixed N 1) p.source b := by
  obtain ⟨F,h,t,q⟩ := p.target_comparison
  let M := F ≫ reindex N (SimplexCategory.δ (1 : Fin 3))
  let P : Bool → (mixed N 1) _⦋2⦌ := p.source
  have e := p.fits M q
  refine ⟨F,sweep P e,t,detect fun b => ?_,funext fun b => ?_,h,fun b => ?_⟩
  · exact (on_edge P e b 1).trans ((panel_faces P b).2.1.trans
      ((wide 1 _).trans ((p.s1 b).trans (congrFun q.symm b))))
  · exact (on_edge P e b 0).trans ((panel_faces P b).1.trans ((wide 2 _).trans (p.s2 b)))
  apply NatTrans.ext
  funext t z
  exact PairRect.paste_eval (foldPanel P) (fun l r i s y =>
    congrFun (NatTrans.congr_app (agree P e l r i) s) y) b z.1 z.2

end Steps

end GLCFoundations.EqualRect
