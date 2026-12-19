import GLCEqualRectGlue
import GLCEqualRectBuild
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

open PairRect (generator K common atTime)
abbrev Shape (S : SSet.{u}) := K.{u} ⟶ mixed S 1
abbrev read (d : Shape S) (b : Bool) : S _⦋3⦌ := d.app (op ⦋1⦌) (generator b)

theorem face (i : Fin 2) (x : S _⦋3⦌) :
    (mixed S 1).δ i x = S.δ (i.castSucc.castSucc) x := by
  change S.map (both (SimplexCategory.δ i) (𝟙 ⦋1⦌)).op x = _
  rw [show both (SimplexCategory.δ i) (𝟙 ⦋1⦌) = SimplexCategory.δ i.castSucc.castSucc from by
    ext j : 3; fin_cases i <;> fin_cases j <;> rfl]; rfl

theorem wide (i : Fin 3) (x : S _⦋4⦌) :
    (mixed S 1).δ i x = S.δ (i.castSucc.castSucc) x := by
  change S.map (both (SimplexCategory.δ i) (𝟙 ⦋1⦌)).op x = _
  rw [show both (SimplexCategory.δ i) (𝟙 ⦋1⦌) = SimplexCategory.δ i.castSucc.castSucc from by
    ext j : 3; fin_cases i <;> fin_cases j <;> rfl]; rfl

theorem shared (d : Shape S) : Compatible (read d) := by
  intro b a
  constructor
  · exact (face 0 _).symm.trans ((common d b a 0).trans (face 0 _))
  exact (face 1 _).symm.trans ((common d b a 1).trans (face 1 _))

theorem degenerate (u : Bool → S _⦋1⦌)
    (e : ∀ b a i, S.δ i (u b) = S.δ i (u a)) :
    ∃ d : K ⟶ S, ∀ b, d.app _ (generator b) = u b := by
  let v (b : Bool) := S.σ 1 (u b)
  have h (b : Bool) : S.δ 1 (v b) = u b := congrFun (S.δ_comp_σ_self (i:=1)) _
  have g (b : Bool) : S.δ 0 (v b) = S.σ 0 (S.δ 0 (u b)) :=
    congrFun (S.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) _
  have m : Fits v := by
    intro b a
    rw [g,g,h,h,e b a 0,e b a 1]
    exact ⟨rfl,rfl⟩
  exact ⟨atTime _ 1 ≫ sweep v m,fun b =>
    (on_edge v m b 1).trans ((panel_faces v b).2.1.trans (h b))⟩

theorem realize (T : Bool → S _⦋3⦌) (e : Compatible T) :
    ∃ d : Shape S, read d = T := by
  obtain ⟨d,q⟩ := degenerate (S:=mixed S 1) T (by
    intro b a i
    rw [face,face]
    fin_cases i
    · exact (e b a).1
    exact (e b a).2)
  exact ⟨d,funext q⟩

end GLCFoundations.EqualRect
