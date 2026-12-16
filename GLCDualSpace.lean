import GLCDualBlocks

/-! # The full simplicial set of cones on a diagram

A parameter simplex has shape Δ[n] ⋆ K. Its pure vertex block is the
varying source, its pure diagram block is fixed. In mixed simplices the
source block precedes the diagram block.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}
open Cocones (block front back both val blocks)


@[ext] structure Data (d : K ⟶ S) (n : ℕ) where
  tip : S _⦋n⦌
  cells : ∀ p, K _⦋p⦌ → S.obj (op (block n p))
  natural : ∀ {p q} (a : ⦋p⦌ ⟶ ⦋q⦌) (x : K _⦋q⦌),
    cells p (K.map a.op x) = S.map (both (𝟙 ⦋n⦌) a).op (cells q x)
  source : ∀ p x, S.map (front n p).op (cells p x) = tip
  diagram : ∀ p x, S.map (back n p).op (cells p x) = d.app _ x

variable {d : K ⟶ S}

def Data.pull (a : ⦋m⦌ ⟶ ⦋n⦌) (z : Data d n) : Data d m where
  tip := S.map a.op z.tip
  cells p x := S.map (both a (𝟙 ⦋p⦌)).op (z.cells p x)
  natural f x := by
    rw [z.natural,← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
      ← op_comp,← op_comp,Cocones.both_comp,Cocones.both_comp,Category.id_comp,Category.comp_id,
      Category.id_comp,Category.comp_id]
  source p x := by
    rw [← FunctorToTypes.map_comp_apply,← op_comp,Cocones.front_both,op_comp,
      FunctorToTypes.map_comp_apply,z.source]
  diagram p x := by
    rw [← FunctorToTypes.map_comp_apply,← op_comp,Cocones.back_both,Category.id_comp,z.diagram]

def over (d : K ⟶ S) : SSet.{u} where
  obj t := Data d t.unop.len
  map θ := Data.pull (arr θ.unop)
  map_id t := by
    funext z
    change Data.pull (𝟙 ⦋t.unop.len⦌) z = z
    apply Data.ext
    · exact FunctorToTypes.map_id_apply _ _
    funext p x
    simp only [Data.pull,Cocones.both_id,op_id,FunctorToTypes.map_id_apply]
  map_comp {r t s} θ ψ := by
    funext z
    change Data.pull (arr ψ.unop ≫ arr θ.unop) z = Data.pull (arr ψ.unop) (Data.pull (arr θ.unop) z)
    apply Data.ext
    · exact FunctorToTypes.map_comp_apply S θ ψ _
    funext p x
    simp only [Data.pull,← FunctorToTypes.map_comp_apply,← op_comp,Cocones.both_comp,Category.id_comp]

def source (d : K ⟶ S) : over d ⟶ S where
  app _ z := z.tip
  naturality _ _ _ := rfl

def restrict (i : L ⟶ K) {e : L ⟶ S} (h : i ≫ d = e) : over d ⟶ over e where
  app _ z := {
    tip := z.tip
    cells := fun p x => z.cells p (i.app _ x)
    natural := fun a x => by rw [FunctorToTypes.naturality,z.natural]
    source := fun _ _ => z.source _ _
    diagram := fun p x => (z.diagram _ _).trans (congrFun (NatTrans.congr_app h _) x) }
  naturality _ _ _ := rfl

theorem restrict_source (i : L ⟶ K) {e : L ⟶ S} (h : i ≫ d = e) :
    restrict i h ≫ source e = source d := rfl

def IsLimitVertex (d : K ⟶ S) (x : (over d) _⦋0⦌) : Prop := Square.IsFinalVertex x

def HasLimit (d : K ⟶ S) : Prop := ∃ x, IsLimitVertex d x

end GLCFoundations.CoherentNerve.Cones
