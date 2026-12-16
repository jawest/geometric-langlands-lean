import GLCSpanReverse

/-!
# The full cocone undercategory and its right mapping spaces

In the two joins Δ[1] ⋆ Δ[n] only the span edges and their common
join face are prescribed. The final Δ[n] varies. Restricting to this
block sends a right mapping simplex to a right mapping simplex.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m : ℕ} {S : SSet.{u}} {f g : S _⦋1⦌} {P T : S _⦋0⦌}

@[ext] structure Joined (f g : S _⦋1⦌) (n : ℕ) where
  left : S _⦋n+2⦌
  right : S _⦋n+2⦌
  front : S.map (base n).op left = f
  other : S.map (base n).op right = g
  shared : S.map (seam n).op left = S.map (seam n).op right

def Joined.pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Joined f g n) : Joined f g m where
  left := S.map (shift (shift θ)).op x.left
  right := S.map (shift (shift θ)).op x.right
  front := by rw [← FunctorToTypes.map_comp_apply, ← op_comp, base_shift, x.front]
  other := by rw [← FunctorToTypes.map_comp_apply, ← op_comp, base_shift, x.other]
  shared := by
    simp only [← FunctorToTypes.map_comp_apply, ← op_comp, seam_shift]
    rw [op_comp, FunctorToTypes.map_comp_apply, x.shared, FunctorToTypes.map_comp_apply]

def under (f g : S _⦋1⦌) : SSet.{u} where
  obj t := Joined f g t.unop.len
  map θ := Joined.pull (arr θ.unop)
  map_id t := by
    funext x
    change Joined.pull (𝟙 ⦋t.unop.len⦌) x = x
    apply Joined.ext <;> simp only [Joined.pull, shift_id, op_id, FunctorToTypes.map_id_apply]
  map_comp θ ψ := by
    funext x
    change Joined.pull (arr ψ.unop ≫ arr θ.unop) x = Joined.pull (arr ψ.unop) (Joined.pull (arr θ.unop) x)
    apply Joined.ext <;> simp only [Joined.pull, shift_comp, op_comp, FunctorToTypes.map_comp_apply]

theorem same_tail (x : Joined f g n) :
    S.map (tailBlock n).op x.left = S.map (tailBlock n).op x.right := by
  let b : ⦋n⦌ ⟶ ⦋n+1⦌ := SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h => by simpa using h⟩
  have h : tailBlock n = b ≫ seam n := by ext i : 3; simp [b, tailBlock, seam, shift]
  rw [h, op_comp, FunctorToTypes.map_comp_apply, x.shared, FunctorToTypes.map_comp_apply]

def target (f g : S _⦋1⦌) : under f g ⟶ S where
  app t x := S.map (tailBlock t.unop.len).op x.left
  naturality i j θ := by
    funext x
    change S.map (tailBlock j.unop.len).op (S.map (shift (shift (arr θ.unop))).op x.left) = _
    rw [← FunctorToTypes.map_comp_apply, ← op_comp, tail_shift, op_comp, FunctorToTypes.map_comp_apply]
    rfl

def vertex (x : Pair f g T 0) : (under f g) _⦋0⦌ :=
  ⟨x.left.val,x.right.val,x.left.front,x.right.front,x.shared⟩

theorem vertex_target (x : Pair f g T 0) : (target f g).app _ (vertex x) = T := by
  refine x.left.back.trans ?_
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _
  rw [h,op_id,FunctorToTypes.map_id_apply]

variable (c : Pair f g P 0) (d : Pair f g T 0)
abbrev maps := Right.space (vertex c) (vertex d)

private theorem nat {i j : SimplexCategoryᵒᵖ} (a : under f g ⟶ S) (θ : i ⟶ j) (x : (under f g).obj i) :
    a.app j ((under f g).map θ x) = S.map θ (a.app i x) := congrFun (a.naturality θ) x

def project : maps c d ⟶ Right.space P T where
  app t x := ⟨(target f g).app _ x.val, by
    constructor
    · rw [← nat, x.property.1, nat,vertex_target]
    rw [← nat, x.property.2, vertex_target]⟩
  naturality _ _ θ := by
    funext x
    apply Subtype.ext
    exact nat (target f g) (extend (arr θ.unop)).op x.val

end GLCFoundations.CoherentNerve.Span.Under
