import GLCTelProject

/-! From the sequence to the full span undercategory. Assemble the constant leg minus its track on each summand and put zero on the other side. Projection recovers all the original data strictly. -/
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

def quiet (a : (ambient k) _⦋n⦌) (X : Ch k) : Panel a (0 : X ⟶ (0 : Ch k)) :=
  Panel.make (blank a _) (emptyFilm a X)
    (fun i t _ => (SignedSpan.res_zero k (atPt a i) t (0 : el (0 : Ch k) _ t)).symm)

theorem quiet_film : (quiet a X).film = emptyFilm a X := Panel.make_film _ _ _
theorem quiet_col : (quiet a X).col.read = blank a _ := Panel.make_col _ _ _

namespace Train
variable (b : Train f a)
def column := Port.combine (family F) (fun j => (b.car j.down).diag.read)
def ribbon (j : ℕ) := (Panel.flat (b.car j).diag).film.sub (b.car j).film
def sheet := Film.gather (family F) (fun j => b.ribbon j.down)

theorem column_pre (j : ℕ) (p : (link i).obj t) :
    (pre (inc F j) _).app t ((b.column.run i).app t p) =
      ((b.car j).diag.read.run i).app t p :=
  merge_pre (family F) (atPt a i) (fun j => ((b.car j.down).diag.read.run i)) p (ULift.up j)

theorem sheet_pre (j : ℕ) (p : (link (bump i)).obj t) :
    (pre (inc F j) _).app t ((b.sheet.run i).app t p) =
      ((b.ribbon j).run i).app t p :=
  merge_pre (family F) (atPt a i) (fun j => (b.ribbon j.down).run i) p (ULift.up j)

theorem ends : Panel.Ends (diff f) b.column b.sheet := by
  intro i t p
  apply detect (family F) _ (t := t)
  rintro ⟨j⟩
  change (pre (inc F j) _).app t _ = (pre (inc F j) _).app t _
  rw [b.sheet_pre,restrict_diff,b.column_pre,b.column_pre]
  change minus (((Panel.flat (b.car j).diag).film.run i).app t (finish p))
    (((b.car j).film.run i).app t (finish p)) = _
  rw [Panel.final,Panel.flat_col,Panel.final,b.seam]
  exact congrArg (fun x : (sHom (F j) (atPt a i)).obj t => minus x _)
    (SignedSpan.res_id k (atPt a i) t (show el (F j) _ t from
      ((b.car j).diag.read.run i).app t p))

def embed : Pairing a (diff f) where
  l := Panel.make _ _ b.ends
  r := quiet a _
  common := by
    apply diag_eq
    intro i t p
    rw [Panel.make_film,← Panel.initial,quiet_film]
    apply detect (family F) _ (t := t)
    rintro ⟨j⟩
    change (pre (inc F j) _).app t _ = (pre (inc F j) _).app t _
    rw [b.sheet_pre]
    change minus (((Panel.flat (b.car j).diag).film.run i).app t (start p))
      (((b.car j).film.run i).app t (start p)) = _
    rw [Panel.initial,Panel.flat_diag,Panel.initial,minus_self]
    exact (map_zero (SignedSpan.res k (atPt a i) (inc F j) t)).symm

theorem embed_col : b.embed.l.col.read = b.column := Panel.make_col _ _ _
theorem embed_film : b.embed.l.film = b.sheet := Panel.make_film _ _ _
theorem embed_node (j : ℕ) : b.embed.node j = (b.car j).diag := by
  apply Cell.injective
  rw [Pairing.node,Cell.via,Port.build_read,b.embed_col]
  exact Port.combine_restrict (family F) (fun j => (b.car j.down).diag.read) (ULift.up j)

theorem retract : b.embed.project = b := by
  apply Train.ext
  funext j
  apply Panel.unique
  · change (b.embed.part j).col.read = _
    rw [Pairing.dest,b.embed_node,b.seam]
  change (b.embed.part j).film = _
  rw [Pairing.part,Panel.make_film,Pairing.track,b.embed_node,b.embed_film,
    show b.embed.r = quiet a _ from rfl,quiet_film]
  apply Film.ext
  funext i
  apply NatTrans.ext
  funext t p
  change minus _ ((pre (inc F j) _).app t (minus ((b.sheet.run i).app t p) (nilAt _ _ _))) = _
  rw [minus_nil,b.sheet_pre]
  exact cancel (((Panel.flat (b.car j).diag).film.run i).app t p) (((b.car j).film.run i).app t p)
end Train

end GLCFoundations.FieldStages.Weights.Telescope
