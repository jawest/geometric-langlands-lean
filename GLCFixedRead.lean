import GLCFixedSquare
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Fixed
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
open SpaceBridge
open MonoidalCategory
open CoherentNerve.Span (reverse)
open Cylinder (point route route_start route_end route_id advance fiber inside revTime revMap)
local notation "𝕀" => EndpointPath.I
open CoherentNerve.Span (turn turn_turn)
variable {W : SSet.{u+1}} {q z : W _⦋0⦌}
abbrev SliceAt (z : W _⦋0⦌) := (Cylinder.slice (X := reverse W) z : SSet)
abbrev proj (z : W _⦋0⦌) := Cylinder.out (X := reverse W) z

theorem moveIndex (f : ⦋m⦌ ⟶ ⦋n⦌) :
    turn (CoherentNerve.Span.shift f) = Right.extend (turn f) := by
  have h := Cylinder.turn_extend (turn f)
  rw [turn_turn] at h
  rw [←h,turn_turn]

theorem last_index (n : ℕ) :
    turn (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0) = Right.tip n := by
  ext i : 3; exact Fin.rev_zero _

def pack (x : W _⦋t.unop.len+1⦌) (h : W.map (Right.tip _).op x = z) :
    (SliceAt (W := W) z).obj t := by
  refine ⟨x,?_⟩
  change W.map (turn (SimplexCategory.const _ _ 0)).op x = z
  rw [last_index];exact h

theorem project (x : (SliceAt (W := W) z).obj t) :
    (proj (W := W) z).app t x = W.map (Right.initial _).op x.val := by
  change W.map (turn (SimplexCategory.δ 0)).op x.val = _
  have e : turn (Right.initial t.unop.len) = SimplexCategory.δ 0 := by
    ext i : 3; simp [turn,Right.initial,SimplexCategory.δ,Fin.rev_castSucc]
  rw [← e,turn_turn]

abbrev At (q z : W _⦋0⦌) := (fiber (proj (W := W) z) q : SSet)

def unpack (x : (At (W := W) q z).obj t) :
    (Right.space (S := W) q z).obj t := by
  refine ⟨x.val.val,?_,?_⟩
  · refine (project (W := W) x.val).symm.trans (x.property.trans ?_)
    change W.map (turn (SimplexCategory.const _ _ 0)).op q = _
    rw [show turn (SimplexCategory.const ⦋t.unop.len⦌ ⦋0⦌ 0) = SimplexCategory.const _ _ 0
      from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _]
  rw [←last_index]
  exact x.val.property

theorem unpack_map (φ : t ⟶ s) (x : (At (W := W) q z).obj t) :
    unpack (W := W) ((At (W := W) q z).map φ x) =
    (Right.space (S := W) q z).map (revMap φ) (unpack (W := W) x) := by
  apply Subtype.ext
  exact congrArg (fun θ => W.map θ.op x.val.val) (moveIndex (Right.arr φ.unop))

theorem rev_rev (φ : t ⟶ s) : revMap (revMap φ) = φ :=
  congrArg Quiver.Hom.op (turn_turn (Right.arr φ.unop))

end GLCFoundations.FilteredField.Fixed
