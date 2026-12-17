import GLCFlagPorts
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

open Bridge (Cell Port)
open Sums (tail_index)
theorem source_of (x : nerve.{u} _⦋n+1⦌) :
    nerve.map (front 0 n).op x = point X ↔ x.obj (pt (first _)) = X := by
  exact simplicialNerveVertices.injective.eq_iff.symm.trans
    (by rw [point,Equiv.apply_symm_apply]; rfl)

abbrev one (X : Kan.{u}) : Δ[0] ⟶ nerve.{u} := SSet.yonedaEquiv.symm (point X)

def singleCell (x : ConeData (one X) n) : Cell x.tip X where
  val := Cocones.read x
  base := (source_of _).mp ((read_base x).trans (Equiv.apply_symm_apply _ _))
  tail := by
    change (nerve.{u}).map (SimplexCategory.δ 0).op _ = _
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


def spread (c : Cocone D) (x : ConeData (one c.pt) n) : Data D n :=
  build (via c (singleCell x).read)

theorem spread_pull (c : Cocone D) (x : ConeData (one c.pt) n) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    spread c (x.pull g) = (spread c x).pull g := by
  apply encode.injective
  rw [← restrict_encode]
  unfold spread
  let w := via c (singleCell x).read
  change Sigma.mk _ (view (build _)) = restrictEntry g (Sigma.mk x.tip (view (build w)))
  rw [view_build,view_build,single_pull]
  refine congrArg (Sigma.mk (nerve.map g.op x.tip)) ?_
  apply Grid.ext
  funext j
  apply Tracks.ext
  funext p d i
  apply NatTrans.ext
  funext t b
  obtain ⟨u,v⟩ := b
  exact (restrict_run g ⟨x.tip,w⟩ d u v).symm

def expand (c : Cocone D) : under (one c.pt) ⟶ under (diagram D) where
  app _ := spread c
  naturality _ _ θ := by funext x;exact spread_pull c x (arr θ.unop)

end GLCFoundations.Spaces.Subsets
