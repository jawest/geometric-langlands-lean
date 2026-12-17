import GLCWeightMirror

/-! # The strict diagram in the actual coherent nerve, and its fixed target fiber -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
abbrev Ch (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ
scoped instance enrichment {k : Type u} [Field k] : SimplicialCategory (Ch k) :=
  mappingSimplicialCategory (A := ModuleCat.{u} k) k
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}

abbrev shape := SSet.uliftFunctor.{u+1}.obj (nerve (Finset (vectors X)))
abbrev ambient (k : Type u) [Field k] := mappingNerve (A := ModuleCat.{u} k) k

def strictStages : shape X ⟶ ambient k where
  app _ a := strict (a.down ⋙ stages X)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

abbrev peak (n : ℕ) := (ambient k).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (point T)

def fiber : SSet.{u+1} where
  obj t := {c : (under (strictStages X)).obj t // c.tip = peak T t.unop.len}
  map θ c := ⟨(under (strictStages X)).map θ c.val,by
    change (ambient k).map θ c.val.tip = _
    rw [c.property,peak,← FunctorToTypes.map_comp_apply]
    rfl⟩
  map_id _ := by funext c; apply Subtype.ext; exact FunctorToTypes.map_id_apply (under (strictStages X)) c.val
  map_comp θ ψ := by
    funext c; apply Subtype.ext; exact FunctorToTypes.map_comp_apply (under (strictStages X)) θ ψ c.val

abbrev chain (j : vectors X) (a : (BK.flag X j) _⦋n⦌) :
    ComposableArrows (Finset (vectors X)) n := {
  obj i := (a.obj i.rev).left.unop
  map f := (a.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f)))).left.unop
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _ }

abbrev mixedCell (c : (fiber T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌) :
    (ambient k).obj (op (block n n)) :=
  c.val.cells.app (op ⦋n⦌) (ULift.up (chain X j a))

theorem baseCell (c : (fiber T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌) :
    (ambient k).map (front n n).op (mixedCell T X c j a) = strict (chain X j a ⋙ stages X) :=
  congrFun (NatTrans.congr_app c.val.base (op ⦋n⦌)) (ULift.up (chain X j a))

theorem tailCell (c : (fiber T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌) :
    (ambient k).map (back n n).op (mixedCell T X c j a) = peak T n :=
  (congrFun (NatTrans.congr_app c.val.tail (op ⦋n⦌)) (ULift.up (chain X j a))).trans c.property

theorem chain_map (j : vectors X) (a : (BK.flag X j) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    chain X j ((BK.flag X j).map θ.op a) =
      (nerve (Finset (vectors X))).map (Span.turn θ).op (chain X j a) := by
  apply ComposableArrows.ext _ (fun _ _ => Subsingleton.elim _ _)
  intro i
  change (a.obj (θ.toOrderHom i.rev)).left.unop =
    (a.obj ((Span.turn θ).toOrderHom i).rev).left.unop
  simp [Span.turn]

theorem mixed_map (c : (fiber T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    mixedCell T X ((fiber T X).map θ.op c) j ((BK.flag X j).map θ.op a) =
      (ambient k).map (diag (Span.turn θ)).op (mixedCell T X c j a) := by
  change (ambient k).map (both (𝟙 ⦋m⦌) θ).op
    (c.val.cells.app (op ⦋m⦌) (ULift.up (chain X j ((BK.flag X j).map θ.op a)))) = _
  rw [chain_map]
  have h := congrFun (c.val.cells.naturality (Span.turn θ).op) (ULift.up (chain X j a))
  change c.val.cells.app (op ⦋m⦌)
    (ULift.up ((nerve (Finset (vectors X))).map (Span.turn θ).op (chain X j a))) =
    (ambient k).map (both (Span.turn θ) (𝟙 ⦋n⦌)).op (mixedCell T X c j a) at h
  rw [h,← FunctorToTypes.map_comp_apply,← op_comp,both_comp,Category.id_comp,Category.comp_id,
    diag,Span.turn_turn]

end GLCFoundations.FieldStages.Weights
