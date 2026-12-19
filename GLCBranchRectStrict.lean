import GLCBranchRectTarget
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.BranchRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {J : Type}
open WalkingParallelFamily (one zero)

local notation "N" => LinearPost.nerve k
open PairRect (atTime)

def strictFamily (j : J → (X ⟶ Y)) : K J ⟶ N where
  app _ x := strict (x.down ⋙ parallelFamily j)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

theorem strictFamily_edge (j : J → (X ⟶ Y)) (i : J) :
    (strictFamily j).app _ (generator i) = edge (j i) := by
  change strict ((ComposableArrows.mk₁ (branch i)) ⋙ parallelFamily j) =
    strict (ComposableArrows.mk₁ _)
  apply congrArg strict
  exact ComposableArrows.ext₁ rfl rfl (by simp only [eqToHom_refl,comp_id,id_comp]; rfl)

theorem strict_base {T : Input J (LinearPost.nerve k)} (p : Steps T) {R : K J ⟶ mixed N 1}
    (e : Matches R (triangle p.a p.h) (triangle p.fork.π p.h) p.bottom) :
    R ≫ diagram N 1 = strictFamily p.j ∧ R ≫ apex N 1 = Cocones.fixed _ (edge p.h) := by
  constructor
  · apply detect
    · intro a
      cases a
      · exact (congrArg ((diagram N 1).app (op ⦋0⦌)) e.1).trans
          (simplicialNerveVertices.injective rfl)
      exact (congrArg ((diagram N 1).app (op ⦋0⦌)) e.2.1).trans
        (simplicialNerveVertices.injective rfl)
    intro i
    exact (congrArg ((diagram N 1).app (op ⦋1⦌)) (e.2.2 i)).trans
      ((EqualRect.ends_of_triple (p.j i) p.fork.π p.h).1.trans (strictFamily_edge p.j i).symm)
  apply tails
  intro a
  cases a
  · exact (congrArg ((N).δ 0) e.1).trans (triangle_faces _ _).2.1
  exact (congrArg ((N).δ 0) e.2.1).trans (triangle_faces _ _).2.1

theorem constant_on_time {V : Type u} {P : SSet.{u}}
    (g : P ⊗ Δ[1] ⟶ Cocones.const V) {b : V}
    (h : atTime _ 0 ≫ g = Cocones.fixed _ b) : g = Cocones.fixed _ b := by
  apply NatTrans.ext
  funext t z
  obtain ⟨x,y⟩ := z
  let l := SimplexCategory.const ⦋0⦌ t.unop 0
  let a := P.map l.op x
  let j : (Δ[1] : SSet.{u}) ⟶ P ⊗ Δ[1] :=
    { app := fun r w => (P.map (SimplexCategory.const r.unop ⦋0⦌ 0).op a,w)
      naturality := by
        intro r s f
        funext w
        refine Prod.ext ?_ rfl
        change _ = P.map f (P.map _ a)
        rw [← FunctorToTypes.map_comp_apply P _ f]
        rfl }
  have v (w : (Δ[1] : SSet.{u}).obj t) :
      g.app t (x,w) = (j ≫ g).app (op ⦋0⦌) ((Δ[1] : SSet).map l.op w) := by
    refine (congrFun (g.naturality l.op) (x,w)).symm.trans ?_
    have e : P.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a := by
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i : 3;fin_cases i;rfl,
        op_id,FunctorToTypes.map_id_apply]
    exact congrArg (fun z => g.app _ (z,(Δ[1] : SSet).map l.op w)) e.symm
  refine (v y).trans ((EqualRect.interval_const (j ≫ g) _ _).trans
    ((v (stdSimplex.const 1 0 _)).symm.trans ?_))
  exact congrFun (NatTrans.congr_app h t) x

end GLCFoundations.BranchRect
