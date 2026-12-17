import GLCRepTransfer
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {T : Ch k} (f : model X ⟶ T)

def vertexEdge : (Sweep.outgoing T X) _⦋0⦌ :=
  ⟨edge f,simplicialNerveVertices.injective rfl,simplicialNerveVertices.injective rfl⟩

theorem into_edge :
    (ins T X).app _ (ULift.up (ordinary T X f)) = vertexEdge X f := by
  refine Eq.trans ?_ (Right.write_read (X := model X) (Y := T) (vertexEdge X f))
  apply congrArg Right.write
  apply Family.ext
  funext i
  have r : i = Corner.first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst i
  apply NatTrans.ext
  funext t w
  exact (congrFun ((eHomEquiv SSet f).naturality (Right.cut w).op) PUnit.unit).symm

def lifted : (full X) _⦋1⦌ :=
  ((joinMap T X).app _ (ULift.up (ordinary T X f))).val

theorem lifted_source : (full X).δ 1 (lifted X f) = root X :=
  (source_zero _).symm.trans ((joinMap T X).app _ (ULift.up (ordinary T X f))).property

theorem lifted_target : (full X).δ 0 (lifted X f) = (cone T X f).val :=
  congrFun (NatTrans.congr_app (join_out T X) _) (ULift.up (ordinary T X f))

theorem lifted_projection : (proj X).app _ (lifted X f) = edge f := by
  let b : (Sweep.maps T X) _⦋0⦌ := ULift.up (ordinary T X f)
  refine Eq.trans ?_ (congrArg Subtype.val (into_edge X f))
  exact (congrArg (fun z : (LMap T X) _⦋0⦌ => z.val.val) (turn_ins T X b)).symm

end GLCFoundations.FieldStages.Weights.Presentation
