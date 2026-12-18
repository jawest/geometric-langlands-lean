import GLCSubstageMapping
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open scoped FieldStages.Weights
open FieldStages.Weights (ambient)
open CoherentNerve CoherentNerve.Cocones
open Simplicial Opposite SimplicialCategory

namespace Poset
variable {P : Type u} [PartialOrder P] {D : P ⥤ Ch k} (q : Cocone D)
/-- The augmented diagram uses a new formal top, even when P already has a maximum. -/
abbrev topObj : WithTop P → Ch k :=
  WithTop.recTopCoe q.pt D.obj

def topMap {s t : WithTop P} (h : s ≤ t) : topObj q s ⟶ topObj q t := by
  induction s using WithTop.recTopCoe <;> induction t using WithTop.recTopCoe
  · exact 𝟙 _
  · exact ((WithTop.not_top_le_coe _) h).elim
  · exact q.ι.app _
  · exact D.map (homOfLE (WithTop.coe_le_coe.mp h))

def augmented : WithTop P ⥤ Ch k where
  obj := topObj q
  map f := topMap q (leOfHom f)
  map_id i := by
    induction i using WithTop.recTopCoe with
    | top => rfl
    | coe s => exact D.map_id s
  map_comp {i j l} f g := by
    induction i using WithTop.recTopCoe <;> induction j using WithTop.recTopCoe <;>
      induction l using WithTop.recTopCoe
    · exact (id_comp _).symm
    · exact ((WithTop.not_top_le_coe _) (leOfHom g)).elim
    · exact ((WithTop.not_top_le_coe _) (leOfHom f)).elim
    · exact ((WithTop.not_top_le_coe _) (leOfHom f)).elim
    · exact (comp_id _).symm
    · exact ((WithTop.not_top_le_coe _) (leOfHom g)).elim
    · exact (q.w (homOfLE (WithTop.coe_le_coe.mp (leOfHom f)))).symm
    · exact D.map_comp (homOfLE (WithTop.coe_le_coe.mp (leOfHom f)))
        (homOfLE (WithTop.coe_le_coe.mp (leOfHom g)))

variable {n m : ℕ}

def append (a : ComposableArrows P n) :
    ComposableArrows (WithTop P) (0+n+1) where
  obj i := if h : i.val < n+1 then ↑(a.obj ⟨i.val,h⟩) else ⊤
  map {i j} f := homOfLE (by
    have h : i.val ≤ j.val := leOfHom f
    by_cases e : j.val < n+1
    · rw [dif_pos e,dif_pos (lt_of_le_of_lt h e)]
      exact WithTop.coe_le_coe.mpr (leOfHom (a.map (homOfLE
        (show (⟨i.val,lt_of_le_of_lt h e⟩ : Idx n) ≤ ⟨j.val,e⟩ from h))))
    rw [dif_neg e]
    exact le_top)

theorem append_front (a : ComposableArrows P n) (i : Idx n) :
    (append a).obj (val (front n 0) i) = ↑(a.obj i) := dif_pos i.isLt

theorem append_back (a : ComposableArrows P n) (j : Idx 0) :
    (append a).obj (val (back n 0) j) = ⊤ :=
  dif_neg (show ¬ n+1+j.val < n+1 from by omega)

theorem append_pull (a : ComposableArrows P n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    append ((nerve P).map f.op a) =
      (nerve (WithTop P)).map (both f (𝟙 ⦋0⦌)).op (append a) := by
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  change _ = (append a).obj (val (both f (𝟙 ⦋0⦌)) i)
  rcases blocks (p := m) (n := 0) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [both_front,append_front]
    exact append_front ((nerve P).map f.op a) j
  rw [both_back,append_back]
  exact append_back ((nerve P).map f.op a) j

abbrev shape (P : Type u) [PartialOrder P] := SSet.uliftFunctor.{u+1}.obj (nerve P)
abbrev vertex (s : P) : (shape P) _⦋0⦌ := ULift.up (ComposableArrows.mk₀ s)
abbrev interval {s t : P} (h : s ≤ t) : (shape P) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (homOfLE h))

def strictDiagram (D : P ⥤ Ch k) : shape P ⟶ ambient k where
  app _ a := strict (a.down ⋙ D)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

def extended : SSet.uliftFunctor.{u+1}.obj (nerve (WithTop P)) ⟶ ambient k where
  app _ a := strict (a.down ⋙ augmented q)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

def cells : shape P ⟶ mixed (ambient k) 0 where
  app _ a := (extended q).app _ (ULift.up (append a.down))
  naturality := by
    intro s t θ
    funext a
    let f := Right.arr θ.unop
    exact (congrArg (fun y => (extended q).app _ (ULift.up y)) (append_pull a.down f)).trans
      (congrFun ((extended q).naturality (both f (𝟙 ⦋0⦌)).op) (ULift.up (append a.down)))

def embed (P : Type u) [PartialOrder P] : P ⥤ WithTop P where
  obj s := ↑s
  map f := homOfLE (WithTop.coe_le_coe.mpr (leOfHom f))

def cone : ConeData (strictDiagram D) 0 where
  tip := Right.point (q.pt)
  cells := cells q
  base := by
    apply NatTrans.ext
    funext t a
    refine (congrFun ((extended q).naturality (front t.unop.len 0).op) (ULift.up (append a.down))).symm.trans ?_
    have e : (nerve (WithTop P)).map (front t.unop.len 0).op (append a.down) =
        a.down ⋙ embed P :=
      ComposableArrows.ext (append_front a.down) (fun _ _ => Subsingleton.elim _ _)
    apply Eq.trans (congrArg (fun y => (extended q).app _ (ULift.up y)) e)
    rfl
  tail := by
    apply NatTrans.ext
    funext t a
    refine (congrFun ((extended q).naturality (back t.unop.len 0).op) (ULift.up (append a.down))).symm.trans ?_
    have e : (nerve (WithTop P)).map (back t.unop.len 0).op (append a.down) =
        ComposableArrows.mk₀ ⊤ := ComposableArrows.ext₀ (append_back a.down 0)
    apply Eq.trans (congrArg (fun y => (extended q).app _ (ULift.up y)) e)
    apply simplicialNerveVertices.injective
    rfl

theorem leg_edge (s : P) : (cone q).cells.app _ (vertex s) = edge (q.ι.app s) := by
  change strict (append (ComposableArrows.mk₀ s) ⋙ augmented q) = _
  apply congrArg (@strict (Ch k) _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  rfl

end Poset

end GLCFoundations.FiniteSubcomplex
