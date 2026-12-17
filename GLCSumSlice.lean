import GLCSumDiscrete
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)

abbrev one (X : Ch k) : Δ[0] ⟶ ambient k := SSet.yonedaEquiv.symm (point X)

def singleCell (x : ConeData (one X) n) : Cell x.tip X where
  val := Cocones.read x
  base := (source_of _).mp ((read_base x).trans (Equiv.apply_symm_apply _ _))
  tail := by
    change (ambient k).map (SimplexCategory.δ 0).op _ = _
    rw [← tail_index]
    exact read_tip x

theorem single_pull (x : ConeData (one X) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    singleCell (x.pull θ) = (singleCell x).pull θ := by
  apply Cell.ext
  change Cocones.read (x.pull θ) = _
  rw [read_pull,both_zero]
  rfl

def singlePack (x : Cell a X) : ConeData (one X) n :=
  pack (one X) x.val (((source_of _).mpr x.base).trans (Equiv.apply_symm_apply _ _).symm)

theorem packed (x : Cell a X) : Cocones.read (singlePack x) = x.val :=
  read_pack _ _ _

theorem packed_tip (x : Cell a X) : (singlePack x).tip = a := by
  rw [← read_tip,packed,tail_index]
  exact x.tail

def expandAt (x : ConeData (one (total F)) n) : ConeData (diagram F) n :=
  spread F x.tip (fun j => Cell.via (inj F j) (singleCell x))

theorem expand_pull (x : ConeData (one (total F)) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    expandAt F (x.pull θ) = (expandAt F x).pull θ := by
  refine Eq.trans ?_ (spread_piece F ((expandAt F x).pull θ))
  unfold expandAt
  apply congrArg (spread F _)
  funext j
  rw [piece_pull,piece_spread,single_pull,Cell.via_pull]

/-- Restriction by every inclusion on every mixed path. The parameter
simplex is unchanged. -/
def expand : under (one (total F)) ⟶ full F where
  app _ := expandAt F
  naturality _ _ θ := by funext x;exact expand_pull F x (arr θ.unop)

theorem expand_target : expand F ≫ targetMap F = target (one (total F)) := rfl

theorem mixed_path (x : ConeData (one (total F)) n) (j : J)
    (v : V.{u} n) (b : (link v).obj t) :
    ((piece F (expandAt F x) j).read.run v).app t b =
      (pre (inj F j) _).app t (((singleCell x).read.run v).app t b) := by
  unfold expandAt
  rw [piece_spread,Cell.via_read]
  rfl

end GLCFoundations.FieldStages.Weights.Sums
