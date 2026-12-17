import GLCDualIndex
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open SSet.modelCategoryQuillen in
theorem kan_of_horns (h : ∀ {n : ℕ} (k : Fin (n+2)) (a : (Λ[n+1,k] : SSet) ⟶ X),
    ∃ w : Δ[n+1] ⟶ X, Λ[n+1,k].ι ≫ w = a) : SSet.KanComplex X := by
  rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, fibration_iff]
  intro U V f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨m, ⟨i⟩⟩ := hf
  constructor
  intro b g sq
  obtain ⟨w,e⟩ := h i b
  exact CommSq.HasLift.mk' ⟨w,e,terminalIsTerminal.hom_ext _ _⟩

def reflect (x : (Δ[n] : SSet.{u}).obj t) : (Δ[n] : SSet.{u}).obj t :=
  ULift.up (turn (arr x.down))

theorem reflect_map (φ : t ⟶ s) (x : (Δ[n] : SSet.{u}).obj t) :
    reflect ((Δ[n] : SSet).map φ x) = (Δ[n] : SSet).map (Cylinder.revMap φ) (reflect x) :=
  congrArg ULift.up (turn_comp (arr φ.unop) (arr x.down))

theorem reflect_twice (x : (Δ[n] : SSet.{u}).obj t) : reflect (reflect x) = x :=
  congrArg ULift.up (turn_turn (arr x.down))

theorem reflect_horn {k : Fin (n+1)} {x : (Δ[n] : SSet.{u}).obj t}
    (h : x ∈ Λ[n,k.rev].obj t) : reflect x ∈ Λ[n,k].obj t := by
  intro e
  apply h
  rw [Set.eq_univ_iff_forall] at e ⊢
  intro j
  rcases e j.rev with ⟨a,ha⟩|ha
  · exact Or.inl ⟨a.rev,Fin.rev_injective ha⟩
  exact Or.inr ((congrArg Fin.rev (show j.rev = k from ha)).symm.trans (Fin.rev_rev j)).symm

theorem reverse_kan (X : SSet.{u}) [SSet.KanComplex X] : SSet.KanComplex (reverse X) := by
  apply kan_of_horns
  intro n k a
  let b : (Λ[n+1,k.rev] : SSet) ⟶ X := {
    app _ x := a.app _ ⟨reflect x.val,reflect_horn x.property⟩
    naturality := by
      intro t s φ
      funext x
      refine Eq.trans ?_ ((congrFun (a.naturality (Cylinder.revMap φ)) ⟨_,reflect_horn x.property⟩).trans ?_)
      · exact congrArg (a.app s) (Subtype.ext (reflect_map φ x.val))
      change X.map (turn (turn (arr φ.unop))).op _ = _
      rw [turn_turn]
      rfl }
  obtain ⟨w,h⟩ := SSet.KanComplex.hornFilling b
  refine ⟨{ app := fun t x => w.app t (reflect x), naturality := ?_ }, ?_⟩
  · intro t s φ
    funext x
    exact (congrArg (w.app s) (reflect_map φ x)).trans
      (congrFun (w.naturality (Cylinder.revMap φ)) (reflect x))
  apply NatTrans.ext
  funext t x
  have hx : reflect x.val ∈ Λ[n+1,k.rev].obj t := reflect_horn (by rw [Fin.rev_rev]; exact x.property)
  exact (congrFun (NatTrans.congr_app h t) ⟨_,hx⟩).symm.trans
    (congrArg (a.app t) (Subtype.ext (reflect_twice x.val)))

end GLCFoundations.Spaces
