import GLCIdemIndex
import Mathlib.CategoryTheory.Filtered.Connected
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}

/-- An object of the comma category with structure arrow e. -/
abbrev marked (n : ℕ) : StructuredArrow Shape.star index :=
  StructuredArrow.mk (Y := n) e

theorem absorb (a : Shape.star ⟶ Shape.star) : a ≫ e = e := by
  exact Bool.and_false (show Bool from a)

def toLater (a : StructuredArrow Shape.star index) {n : ℕ} (h : a.right < n) :
    a ⟶ marked n :=
  StructuredArrow.homMk (homOfLE h.le) ((congrArg (fun t => a.hom ≫ t) (index_strict h)).trans
    (absorb a.hom))

theorem comma_filtered : IsFiltered (StructuredArrow Shape.star index) where
  nonempty := ⟨marked 0⟩
  cocone_objs a b :=
    ⟨marked (max a.right b.right + 1),toLater a (Nat.lt_succ_of_le (le_max_left _ _)),
      toLater b (Nat.lt_succ_of_le (le_max_right _ _)),trivial⟩
  cocone_maps _ b _ _ := ⟨b,𝟙 _,StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

/-- Ordinary categorical finality. -/
theorem index_final : index.Final where
  out d := by
    cases d
    letI := comma_filtered
    exact IsFiltered.isConnected _

/-- Both the identity and a constant functor map to the same shift.
This records more than connectedness of the comma category. -/
def later : StructuredArrow Shape.star index ⥤ StructuredArrow Shape.star index where
  obj a := marked (a.right + 1)
  map {a b} g := StructuredArrow.homMk (homOfLE (Nat.succ_le_succ (leOfHom g.right))) (by
    change e ≫ (if a.right + 1 = b.right + 1 then 𝟙 Shape.star else e) = e
    split
    · exact Category.comp_id _
    exact square)
  map_id _ := StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  map_comp _ _ := StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

def advanceComma : 𝟭 _ ⟶ later where
  app a := toLater a (Nat.lt_succ_self _)
  naturality _ _ _ := StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

def fromBase : (Functor.const _).obj (marked 0) ⟶ later where
  app a := toLater (marked 0) (Nat.succ_pos a.right)
  naturality _ _ _ := StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

end GLCFoundations.FieldStages.Weights.Telescope.Idem
