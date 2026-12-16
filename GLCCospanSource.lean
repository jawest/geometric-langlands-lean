import GLCCospanFixed

/-! # The fixed-source space is the strict fiber of the vertex projection -/
open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Reflection
open Corner Right Span
variable {m n : ℕ} {i j l : V.{u} n} {t : SimplexCategoryᵒᵖ}
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

open MonoidalCategory Limits Span.Under
variable {S : SSet.{u}} (f g : S _⦋1⦌) (K : S _⦋0⦌)

/-- Drop the constant initial block condition, retaining both cospan edges. -/
abbrev over := reverse (under (S := reverse S) f g)

def source : over f g ⟶ S where
  app t x := S.map (turn (tailBlock t.unop.len)).op x.left
  naturality := by
    intro r s θ
    funext x
    change S.map (turn (tailBlock s.unop.len)).op
      (S.map (turn (shift (shift (turn (arr θ.unop))))).op x.left) =
      S.map (arr θ.unop).op (S.map (turn (tailBlock r.unop.len)).op x.left)
    rw [← FunctorToTypes.map_comp_apply,← op_comp,← turn_comp,tail_shift,turn_comp,
      turn_turn,op_comp,FunctorToTypes.map_comp_apply]

def inclusion : cones f g K ⟶ over f g where
  app _ x := ⟨x.left.val,x.right.val,x.left.front,x.right.front,x.shared⟩
  naturality _ _ _ := rfl

def vertexMap : 𝟙_ SSet ⟶ S where
  app t _ := S.map (SimplexCategory.const t.unop ⦋0⦌ 0).op K
  naturality := by
    intro r s θ
    funext x
    exact (FunctorToTypes.map_comp_apply S (SimplexCategory.const r.unop ⦋0⦌ 0).op θ K)

def trivial : cones f g K ⟶ 𝟙_ SSet where
  app _ _ := PUnit.unit
  naturality _ _ _ := rfl

private def liftSource (s : PullbackCone (source f g) (vertexMap K)) :
    s.pt ⟶ cones f g K where
  app t a := by
    let x : Joined (S := reverse S) f g t.unop.len := s.fst.app t a
    have h : (reverse S).map (tailBlock t.unop.len).op x.left =
        (reverse S).map (SimplexCategory.const _ ⦋0⦌ 0).op K :=
      congrFun (NatTrans.congr_app s.condition t) a
    exact ⟨⟨x.left,x.front,h⟩,⟨x.right,x.other,(same_tail x).symm.trans h⟩,x.shared⟩
  naturality := by
    intro r s' θ
    funext a
    apply Pair.ext <;> apply Wing.ext
    · exact congrArg Joined.left (congrFun (s.fst.naturality θ) a)
    exact congrArg Joined.right (congrFun (s.fst.naturality θ) a)

theorem fixed_pullback : IsPullback (inclusion f g K) (trivial f g K)
    (source f g) (vertexMap K) := by
  have w : inclusion f g K ≫ source f g = trivial f g K ≫ vertexMap K := by
    apply NatTrans.ext
    funext t x
    exact x.left.back
  refine ⟨⟨w⟩,⟨PullbackCone.IsLimit.mk _ (liftSource f g K) ?_ ?_ ?_⟩⟩
  · intro s
    rfl
  · intro s
    rfl
  intro s a h _
  apply NatTrans.ext
  funext t x
  apply Pair.ext <;> apply Wing.ext
  · exact congrArg Joined.left (congrFun (NatTrans.congr_app h t) x)
  exact congrArg Joined.right (congrFun (NatTrans.congr_app h t) x)

end GLCFoundations.CoherentNerve.Reflection
