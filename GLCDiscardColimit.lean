import GLCDiscardDisk
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Spaces.Subsets (Word)
variable {k : Type u} [Field k]
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}

variable (B : Ch k) (F : J → Ch k)
abbrev thick := stages (sums F) B
abbrev cocone : Data (thick B F) 0 :=
  along (projection (sums F) B) (root F)
abbrev inclusion (s : Finset J) : (thick B F).obj s ⟶ ∐ F :=
  (projection (sums F) B).app s ≫ FiniteSupport.inc F s

theorem tracks {p : ℕ} {t : SimplexCategoryᵒᵖ} (s : Word J p) (l : V.{u} p)
    (u : (Right.leg l).obj t) :
    track (cocone B F) s l u = constAt (inclusion B F (s.obj l.down)) t := by
  have a := along_run (projection (sums F) B) (root F) (first 0) s l u (Span.direct t)
  exact a.trans ((congrArg (fun x => comp (constAt ((projection (sums F) B).app (s.obj l.down)) t) x)
    (track_root F s u)).trans (strict_pair _ _))

theorem colimit (H : Homotopy (𝟙 B) 0) :
    IsColimitVertex (Direct.diagram (thick B F)) (cocone B F) := by
  letI : SSet.Quasicategory (SimplicialNerve (Ch k)) := mappingNerve_quasicategory k
  obtain ⟨M,a,b⟩ := reduction (sums F) B H
  exact transfer (projection (sums F) B) (sectionMap (sums F) B)
    (fun _ => biprod.inl_fst) M a b (root F) (Direct.colimit F)

end GLCFoundations.FieldStages.Weights.Discard
