import GLCSumVertex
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
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)

abbrev actualEdge (f : X ⟶ Y) : (rightMaps k Y X) _⦋0⦌ :=
  ⟨edge f,simplicialNerveVertices.injective rfl,simplicialNerveVertices.injective rfl⟩

theorem on_identity (j : J) :
    (project F (total F) j).app _ (actualEdge (𝟙 _)) = actualEdge (inj F j) := by
  refine Eq.trans ?_ (Right.write_read (X := F j) (Y := total F) (actualEdge (inj F j)))
  apply congrArg Right.write
  apply Family.ext
  funext i
  have e : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst i
  apply NatTrans.ext
  funext t b
  change (pre (inj F j) (total F)).app t ((eHomEquiv SSet (𝟙 (total F))).app t PUnit.unit) =
    (eHomEquiv SSet (inj F j)).app t PUnit.unit
  rw [eHomEquiv_id,pre,← ConeTrack.precomposition]
  exact congrFun (NatTrans.congr_app (e_comp_id SSet (F j) (total F)) t)
    ((eHomEquiv SSet (inj F j)).app t PUnit.unit)

theorem single_identity (Y : Ch k) :
    Cocones.read (d := one Y) (n := 0) (lastCone (one Y)) = edge (𝟙 Y) := by
  rw [lastCone_read,one,Equiv.apply_symm_apply,ConeRotation.identity_edge,
    show Cocones.crush 0 0 = SimplexCategory.σ 0 from
      by ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _]
  rfl

/-- The canonical mixed edges are the ordinary coproduct inclusions. -/
theorem canonical_leg (j : J) : (piece F (canonical F) j).val = edge (inj F j) := by
  let x := singleCell (X := total F) (n := 0) (lastCone (one (total F)))
  have h : asVertex x (canonical_target F) = actualEdge (𝟙 (total F)) :=
    Subtype.ext (single_identity _)
  have g := via_vertex F j x (canonical_target F)
  rw [h,on_identity] at g
  have e : piece F (canonical F) j = Cell.via (inj F j) x :=
    piece_spread F (fun j => Cell.via (inj F j) x) j
  rw [e]
  exact congrArg Subtype.val g.symm

theorem coproduct :
    IsColimitVertex (diagram F) (canonical F) ∧
    (targetMap F).app _ (canonical F) = point (total F) ∧
    ∀ j, (piece F (canonical F) j).val = edge (Sigma.ι F j) :=
  ⟨colimit F,canonical_target F,canonical_leg F⟩

end GLCFoundations.FieldStages.Weights.Sums
