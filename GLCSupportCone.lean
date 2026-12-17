import GLCSupportTop
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

abbrev shape (J : Type u) := SSet.uliftFunctor.{u+1}.obj (nerve (Finset J))
abbrev vertex (s : Finset J) : (shape J) _⦋0⦌ := ULift.up (ComposableArrows.mk₀ s)
abbrev interval {s t : Finset J} (h : s ≤ t) : (shape J) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (homOfLE h))

def strictDiagram : shape J ⟶ ambient k where
  app _ a := strict (a.down ⋙ diagram F)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

def extended : SSet.uliftFunctor.{u+1}.obj (nerve (WithTop (Finset J))) ⟶ ambient k where
  app _ a := strict (a.down ⋙ augmented F)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

def cells : shape J ⟶ mixed (ambient k) 0 where
  app _ a := (extended F).app _ (ULift.up (append a.down))
  naturality := by
    intro s t θ
    funext a
    let f := Right.arr θ.unop
    exact (congrArg (fun y => (extended F).app _ (ULift.up y)) (append_pull a.down f)).trans
      (congrFun ((extended F).naturality (both f (𝟙 ⦋0⦌)).op) (ULift.up (append a.down)))

def embed (J : Type u) : Finset J ⥤ WithTop (Finset J) where
  obj s := ↑s
  map f := homOfLE (WithTop.coe_le_coe.mpr (leOfHom f))

def cone : ConeData (strictDiagram F) 0 where
  tip := Right.point (∐ F)
  cells := cells F
  base := by
    apply NatTrans.ext
    funext t a
    refine (congrFun ((extended F).naturality (front t.unop.len 0).op) (ULift.up (append a.down))).symm.trans ?_
    have e : (nerve (WithTop (Finset J))).map (front t.unop.len 0).op (append a.down) =
        a.down ⋙ embed J :=
      ComposableArrows.ext (append_front a.down) (fun _ _ => Subsingleton.elim _ _)
    apply Eq.trans (congrArg (fun y => (extended F).app _ (ULift.up y)) e)
    rfl
  tail := by
    apply NatTrans.ext
    funext t a
    refine (congrFun ((extended F).naturality (back t.unop.len 0).op) (ULift.up (append a.down))).symm.trans ?_
    have e : (nerve (WithTop (Finset J))).map (back t.unop.len 0).op (append a.down) =
        ComposableArrows.mk₀ ⊤ := ComposableArrows.ext₀ (append_back a.down 0)
    apply Eq.trans (congrArg (fun y => (extended F).app _ (ULift.up y)) e)
    apply simplicialNerveVertices.injective
    rfl

theorem leg_edge (s : Finset J) : (cone F).cells.app _ (vertex s) = edge (inc F s) := by
  change strict (append (ComposableArrows.mk₀ s) ⋙ augmented F) = _
  apply congrArg (@strict (Ch k) _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  rfl

end GLCFoundations.FieldStages.Weights.FiniteSupport
