import GLCTelSpine
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex

section
variable {S : SSet.{u}} (e : ℕ → S _⦋1⦌) (h : ∀ j, S.δ 0 (e j) = S.δ 1 (e (j+1)))

def attach (b : Segment.{u} n) := S.map b.flag.op (e b.j)
include h in
theorem attach_place (j : ℕ) (θ : ⦋n⦌ ⟶ ⦋1⦌) :
    attach e (Segment.place.{u} j θ) = S.map θ.op (e j) := by
  unfold Segment.place
  split
  · rfl
  next w =>
    rw [Segment.one θ w,attach]
    dsimp only
    rw [op_comp,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]
    exact congrArg (S.map _) (h j).symm

def assemble (h : ∀ j, S.δ 0 (e j) = S.δ 1 (e (j+1))) : spine ⟶ S where
  app _ b := attach e b
  naturality r t θ := by
    funext b
    exact (attach_place e h b.j (arr θ.unop ≫ b.flag)).trans
      (FunctorToTypes.map_comp_apply S b.flag.op θ (e b.j))

theorem assemble_gen (j : ℕ) :
    (assemble e h).app (op ⦋1⦌) (generator j) = e j := by
  change S.map (𝟙 ⦋1⦌).op (e j) = _
  rw [op_id,FunctorToTypes.map_id_apply]

theorem spine_ext {p q : spine ⟶ S} (h : ∀ j,
    p.app (op ⦋1⦌) (generator j) = q.app (op ⦋1⦌) (generator j)) : p = q := by
  apply NatTrans.ext
  funext t b
  have e : spine.map b.flag.op (generator b.j) = b := by
    apply Segment.determine
    intro i
    exact Segment.at_cut _ _ i
  refine (congrArg (p.app t) e.symm).trans ?_
  refine (congrFun (p.naturality b.flag.op) (generator b.j)).trans ?_
  refine (congrArg (S.map b.flag.op) (h b.j)).trans ?_
  exact (congrFun (q.naturality b.flag.op) (generator b.j)).symm.trans (congrArg (q.app t) e)
end

variable (f)
def sequence : spine ⟶ ambient k :=
  assemble (fun j => edge (f j)) (fun _ => simplicialNerveVertices.injective rfl)

theorem sequence_gen (j : ℕ) : (sequence f).app (op ⦋1⦌) (generator j) = edge (f j) :=
  assemble_gen _ _ j

theorem back_one (n : ℕ) : back 1 n = tailBlock n := by
  ext i : 3
  exact Fin.ext (Nat.add_comm 2 i.val)

theorem both_left (n : ℕ) :
    both (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋n⦌) = SimplexCategory.δ 0 := by
  ext x : 3
  rcases blocks (p := 0) (n := n) x with ⟨i,rfl⟩|⟨i,rfl⟩
  · fin_cases i;exact both_front _ _ _
  refine (both_back _ _ i).trans ?_
  rw [tail_index,back_one]
  rfl

theorem both_right (n : ℕ) :
    both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋n⦌) = seam n := by
  ext x : 3
  rcases blocks (p := 0) (n := n) x with ⟨i,rfl⟩|⟨i,rfl⟩
  · fin_cases i;exact both_front _ _ _
  refine (both_back _ _ i).trans ?_
  rw [tail_index,back_one]
  rfl

end GLCFoundations.FieldStages.Weights.Telescope
