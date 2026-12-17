import GLCTelSection

/-! The section commutes with parameter maps. The other composite fixes any span cocone with zero right track, in particular the canonical cone. -/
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

theorem empty_source (p : Port a (0 : Ch k)) : p = blank a _ := by
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t b
  let x : el (0 : Ch k) (atPt a i) t := (p.run i).app t b
  have e := SignedSpan.res_id k (atPt a i) t x
  rw [show 𝟙 (0 : Ch k) = 0 from Subsingleton.elim _ _,SignedSpan.res_zero] at e
  exact e.symm

theorem quiet_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    quiet ((ambient k).map θ.op a) X = (quiet a X).pull θ := by
  apply Panel.unique
  · rw [quiet_col,empty_source ((quiet a X).pull θ).col.read]
  apply Film.ext
  funext i
  apply NatTrans.ext
  funext t b
  rw [Panel.pull_film,quiet_film,quiet_film]
  rfl

namespace Train
variable (b : Train f a)
theorem embed_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) : (b.pull θ).embed = b.embed.pull θ := by
  apply Pairing.ext
  · change (b.pull θ).embed.l = b.embed.l.pull θ
    apply Panel.unique
    · rw [Panel.pull_col,embed_col]
      apply Port.ext
      funext i
      apply NatTrans.ext
      funext t p
      rw [Cell.pull_read,embed_col]
      apply detect (family F) _ (t := t)
      rintro ⟨j⟩
      change (pre (inc F j) _).app t _ = (pre (inc F j) _).app t _
      erw [column_pre,b.column_pre j (Cell.pushed θ p)]
      change (((b.car j).pull θ).diag.read.run i).app t p = _
      rw [Panel.pull_diag,Cell.pull_read]
    apply Film.ext
    funext i
    apply NatTrans.ext
    funext t p
    rw [Panel.pull_film,embed_film,embed_film]
    apply detect (family F) _ (t := t)
    rintro ⟨j⟩
    change (pre (inc F j) _).app t _ = (pre (inc F j) _).app t _
    erw [sheet_pre,b.sheet_pre (i := act θ i) j (Cell.pushed (Span.shift θ) p)]
    change minus (((Panel.flat ((b.car j).pull θ).diag).film.run i).app t p)
      ((((b.car j).pull θ).film.run i).app t p) = _
    rw [Panel.pull_diag,Panel.flat_pull,Panel.pull_film,Panel.pull_film]
    rfl
  exact quiet_pull _
end Train

namespace Pairing
variable (v : Pairing a (diff f))

theorem centered (h : v.r.film = emptyFilm a _) : v.project.embed = v := by
  apply Pairing.ext
  · apply Panel.unique
    · rw [Train.embed_col]
      apply Port.joint (family F)
      rintro ⟨j⟩
      rw [Train.column,Port.combine_restrict]
      change (v.part j).diag.read = _
      rw [source,node,Cell.via,Port.build_read]
    rw [Train.embed_film]
    apply Film.ext
    funext i
    apply NatTrans.ext
    funext t p
    apply detect (family F) _ (t := t)
    rintro ⟨j⟩
    change (pre (inc F j) _).app t _ = (pre (inc F j) _).app t _
    rw [Train.sheet_pre]
    change minus (((Panel.flat (v.part j).diag).film.run i).app t p)
      (((v.part j).film.run i).app t p) = _
    rw [source,part,Panel.make_film,track,h]
    change minus _ (minus _ ((pre _ _).app t (minus _ (nilAt _ _ _)))) = _
    rw [minus_nil,cancel]
  apply Panel.unique
  · rw [empty_source v.project.embed.r.col.read,empty_source v.r.col.read]
  exact quiet_film.trans h.symm
end Pairing

end GLCFoundations.FieldStages.Weights.Telescope
