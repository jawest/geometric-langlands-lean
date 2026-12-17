import GLCTelShift

/-! From the full span undercategory to the sequence. Subtract the two tracks to remove their shared initial leg, then subtract the resulting track from the constant summand leg. -/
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

namespace Pairing
variable (v : Pairing a (diff f))

def node (j : ℕ) := Cell.via (inc F j) v.l.col

def track (j : ℕ) := (Panel.flat (v.node j)).film.sub
  (Film.via (inc F j) (v.l.film.sub v.r.film))

theorem initial (j : ℕ) (b : (link i).obj t) :
    ((v.track j).run i).app t (start b) = ((v.node j).read.run i).app t b := by
  change minus (((Panel.flat (v.node j)).film.run i).app t (start b))
    ((pre (inc F j) _).app t (minus ((v.l.film.run i).app t (start b))
      ((v.r.film.run i).app t (start b)))) = _
  rw [Panel.initial,Panel.flat_diag,Panel.initial,Panel.initial,v.common,minus_self]
  have e : (pre (inc F j) (atPt a i)).app t (nilAt _ _ _) = nilAt _ _ _ :=
    map_zero (SignedSpan.res k (atPt a i) (inc F j) t)
  rw [e,minus_nil]

theorem ends (j : ℕ) : Panel.Ends (f j) (v.node (j+1)).read (v.track j) := by
  intro i t b
  change minus (((Panel.flat (v.node j)).film.run i).app t (finish b))
    ((pre (inc F j) _).app t (minus ((v.l.film.run i).app t (finish b))
      ((v.r.film.run i).app t (finish b)))) = _
  rw [Panel.final,Panel.flat_col,Panel.final,Panel.final]
  have idp (x : (sHom (F j) (atPt a i)).obj t) : (pre (𝟙 _) _).app t x = x :=
    SignedSpan.res_id k (atPt a i) t (show el (F j) _ t from x)
  have zp (x : (sHom (0 : Ch k) (atPt a i)).obj t) :
      (pre (0 : sum F ⟶ (0 : Ch k)) _).app t x = nilAt _ _ _ :=
    SignedSpan.res_zero k (atPt a i) t (show el (0 : Ch k) _ t from x)
  rw [idp,zp,minus_nil,restrict_diff,node,node,Cell.via_read,Cell.via_read,cancel]

def part (j : ℕ) : Panel a (f j) := Panel.make _ _ (v.ends j)

theorem source (j : ℕ) : (v.part j).diag = v.node j := by
  apply diag_eq
  intro i t b
  rw [part,Panel.make_film,v.initial]

theorem dest (j : ℕ) : (v.part j).col = v.node (j+1) := by
  apply Cell.injective
  rw [part,Panel.make_col]

def project : Train f a where
  car := v.part
  seam j := by rw [v.dest,v.source]

theorem node_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (j : ℕ) :
    (v.pull θ).node j = (v.node j).pull θ := by
  change Cell.via _ (v.l.pull θ).col = _
  rw [Panel.pull_col,node,Cell.via_pull]

theorem project_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (v.pull θ).project = v.project.pull θ := by
  apply Train.ext
  funext j
  apply Panel.unique
  · change (((v.pull θ).part j).col).read = (((v.part j).pull θ).col).read
    rw [Panel.pull_col,dest,dest,node_pull]
  change ((v.pull θ).part j).film = ((v.part j).pull θ).film
  apply Film.ext
  funext i
  apply NatTrans.ext
  funext t b
  rw [Panel.pull_film,part,part,Panel.make_film,Panel.make_film,track,track,
    node_pull,Panel.flat_pull]
  change minus ((((Panel.flat (v.node j)).pull θ).film.run i).app t b) _ = _
  rw [Panel.pull_film]
  rfl
end Pairing

end GLCFoundations.FieldStages.Weights.Telescope
