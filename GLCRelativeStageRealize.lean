import GLCRelativeStageTrack
import GLCSimplexStageTest
import GLCJoinLiftRight

/-! Specialize the finite-face argument to actual coherent triangles.
Also read the full boundary of a right mapping simplex in the nerve. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J}

open SimplicialModule ConeTrack CoherentNerve
variable {k : Type u} [Field k] {A B T : Ch k} {D : J ⥤ Ch k} {q : Cocone D}

theorem liftTrackOf (h : IsColimit ((maps A ⋙ forgetToSSet k).mapCocone q))
    (f : A ⟶ B) (g : B ⟶ D.obj i) (l : A ⟶ D.obj i)
    (w : Track f (g ≫ q.ι.app i) (l ≫ q.ι.app i)) :
    ∃ j : J, ∃ p : i ⟶ j, ∃ y : Track f (g ≫ D.map p) (l ≫ D.map p),
      ((FiberCone.push k A (q.ι.app j)).app (op ⦋1⦌)).hom y.path = w.path ∧
      (w.read ≠ 0 → y.read ≠ 0) := by
  let b : Fin 2 → (mappingModule k A (D.obj i)) _⦋0⦌ :=
    ![(vertexHomEquiv k _ _).symm (f ≫ g), (vertexHomEquiv k _ _).symm l]
  obtain ⟨j,p,x,hx,c⟩ := liftFaces h (n:=0) (i:=i) b w.path (by
    intro r
    fin_cases r
    · exact w.tgt.trans (by rw [← assoc]; exact (Track.vertex (f ≫ g) _).symm)
    exact w.src.trans (Track.vertex l _).symm)
  let y : Track f (g ≫ D.map p) (l ≫ D.map p) := {
    path := x
    src := (c 1).trans (Track.vertex l (D.map p))
    tgt := (c 0).trans ((Track.vertex (f ≫ g) (D.map p)).trans (by rw [assoc])) }
  refine ⟨j,p,y,hx,?_⟩
  intro ne e
  apply ne
  have v := congrArg (fun m => ModuleCat.Hom.hom m y.path)
    (FieldStages.Mapping.read_push q.pt (A:=A) (q.ι.app j) 1)
  dsimp only at v
  rw [ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply] at v
  have a : ((FiberCone.push k A (q.ι.app j)).app (op ⦋1⦌)).hom y.path = w.path := hx
  exact (congrArg (simplexRead k A q.pt 1).hom a).symm.trans
    (v.trans ((congrArg ((postcompose (R:=k) (F:=A) (q.ι.app j)).f (-(1 : ℤ))).hom e).trans
      (map_zero _)))

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
open CoherentNerve.Cocones.Lifting
theorem nerveBoundary {n : ℕ} (x : (rightMaps k T A) _⦋n+1⦌)
    (b : Fin (n+2) → (rightMaps k T A) _⦋n⦌)
    (e : ∀ r, (rightMaps k T A).δ r x = b r) :
    (∀ r : Fin (n+2), (mappingNerve k).δ r.castSucc x.val = (b r).val) ∧
    (mappingNerve k).δ (Fin.last (n+2)) x.val =
      (mappingNerve k).map (SimplexCategory.const ⦋n+1⦌ ⦋0⦌ 0).op (Right.point A) := by
  refine ⟨fun r => ?_,right_last x⟩
  rw [← e r]
  exact right_face x r

end GLCFoundations.FilteredField.RelativeStage
