import GLCLiftWindowPalette
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)

variable [SSet.Quasicategory S] {H : Box J ⟶ S}

def localAt (h : Marked H) : Local (row H 0) (forgetShade J) where
  atW z := tile H (SimplexCategory.const _ _ (tone z 0)) ((forgetShade J).app _ z).down le_rfl
  initial _ := primary H h _ _

def prescribed (h : Marked H) : Draft (localAt h) where
  dom := ordered J
  val {t} z a _ l := tile H (n:=t.unop.len) (time z a) ((forgetShade J).app _ z).down l
  lower {t} z a {_ _} e l := LiftWindow.lower H (n:=t.unop.len) (time z a) ((forgetShade J).app _ z).down e l
  nat {t s} θ z a _ l := pull H (n:=t.unop.len) (m:=s.unop.len) (time z a) (Right.arr θ.unop) ((forgetShade J).app _ z) l _
  base z a i l := by
    have e : time z a = SimplexCategory.const ⦋0⦌ ⦋1⦌ (tone z 0) := by
      ext j : 3;fin_cases j;rfl
    rw [e]
    exact (lower H (n:=0) (SimplexCategory.const _ _ (tone z 0)) ((forgetShade J).app _ z).down l le_rfl).symm

/-- Complete all alternating strings, retaining the original ordered
prism on every simplex, including its mixed simplices. -/
theorem prolong (h : Marked H) :
    ∃ d : shape (Walk J) ⟶ S, (∀ b, act (rail J b) ≫ d = row H b) ∧
      ∀ t z (a : z ∈ (ordered J).obj t),
        d.app t z = H.app t ((forgetShade J).app _ z,ULift.up (time z a)) := by
  obtain ⟨d,e⟩ := (prescribed h).complete
  refine ⟨d,?_,e⟩
  intro b
  apply NatTrans.ext
  funext t x
  exact e t ((act (rail J b)).app _ x) (show Monotone (fun _ : Fin (t.unop.len+1) => b) from monotone_const)

end GLCFoundations.LiftWindow
