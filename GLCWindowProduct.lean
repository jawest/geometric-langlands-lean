import GLCWindowChains
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber
open FieldStages.Outgoing (raw entry closed lift_zero)
local notation "M" => FieldStages.Mod k
variable (h : flat T)

open FieldStages.Weights.Discard (comp constAt triple)
open FiberCone (push push_eq postcomposition)
variable (I A)

def fan : Fan (fun _ : I => tr.obj (linearHomComplex k A T)) :=
  Fan.mk (tr.obj (linearHomComplex k A (power I T))) (fun i =>
    tr.map (postcompose (R := k) (F := A) (projection h i)))

set_option maxHeartbeats 500000 in
def limiting : IsLimit (fan A I h) := by
  apply HomologicalComplex.isLimitOfEval
  intro n
  let E := eval M (ComplexShape.down ℕ) n
  let R := Discrete.functor (fun _ : I => tr.obj (linearHomComplex k A T)) ⋙ E
  letI : ReflectsLimit R (forget M) := reflectsLimit_of_reflectsIsomorphisms _ _
  apply isLimitOfReflects (forget M)
  apply Nonempty.some
  apply (Types.isLimit_iff _).mpr
  intro z _
  obtain ⟨x,hx,ux⟩ := chains h (A := A) (n := n) (fun i => z ⟨i⟩)
  exact ⟨x,fun j => hx j.as,fun y hy => ux y fun i => hy ⟨i⟩⟩

variable {I A}
abbrev post (f : X ⟶ Y) (x : (sHom A X).obj t) : (sHom A Y).obj t :=
  (SimplicialModule.underlyingMap (push k A f)).app t x

theorem post_comp (f : X ⟶ Y) (x : (sHom A X).obj t) :
    post f x = comp x (constAt f t) :=
  congrFun (NatTrans.congr_app (postcomposition k A f).symm t) x

include h in
theorem simplices (z : I → (sHom A T).obj t) :
    ∃! x : (sHom A (power I T)).obj t, ∀ i, post (projection h i) x = z i := by
  let E := (evaluation SimplexCategoryᵒᵖ M).obj t
  let R := Discrete.functor (fun _ : I => tr.obj (linearHomComplex k A T)) ⋙
    Abelian.DoldKan.Γ ⋙ E ⋙ forget M
  letI : (Abelian.DoldKan.Γ (A := M)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := M)).inverse.IsEquivalence
  let l := isLimitOfPreserves (forget M)
    (isLimitOfPreserves E (isLimitOfPreserves Abelian.DoldKan.Γ (limiting A I h)))
  have e : ∀ i j : Discrete I, ∀ f : i ⟶ j, R.map f (z i.as) = z j.as := by
    rintro ⟨i⟩ ⟨j⟩ f
    obtain rfl : i = j := Discrete.eq_of_hom f
    rw [show f = 𝟙 _ by subsingleton,R.map_id];rfl
  obtain ⟨x,hx,ux⟩ := (Types.isLimit_iff _).mp ⟨l⟩ (fun j => z j.as) (fun {_ _} f => e _ _ f)
  simp only [post,push_eq]
  exact ⟨x,fun i => hx ⟨i⟩,fun y hy => ux y fun j => hy j.as⟩

end GLCFoundations.FilteredField.Windows
