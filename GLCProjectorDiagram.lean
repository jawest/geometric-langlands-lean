import GLCProjectorReflect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}

open Transfer
abbrev incP (k : Type u) [Field k] := PerfectNerve.inclusion k
variable (D : shape.{u+1} ⟶ PerfectNerve.nerve k)

theorem generator :
    ∃ (X : Ch k) (f : X ⟶ X), Good X ∧ (D ≫ incP k).app _ (extra star) = edge f := by
  let A := D ≫ incP k
  let x := D.app _ star
  let X := simplicialNerveVertices (C := Ch k) x.val
  have hx : Good X := by
    have q : PerfectNerve.eligible (PerfectNerve.atV x.val 0) := x.property 0
    rw [PerfectNerve.atV,show PerfectNerve.pt (0 : Fin 1) = 𝟙 _ from
      by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,op_id,FunctorToTypes.map_id_apply] at q
    exact q
  have w : A.app _ star = Right.point X := simplicialNerveVertices.injective rfl
  have r : (ambient k).δ 1 (Transfer.leg star (baseCone A)) = A.app _ star :=
    (namedLeg star (baseCone A)).src_eq
  have l : (ambient k).δ 0 (Transfer.leg star (baseCone A)) = A.app _ star :=
    (namedLeg star (baseCone A)).tgt_eq
  obtain ⟨f,e⟩ := chain_of_edge _ (r.trans w) (l.trans w)
  exact ⟨X,f,hx,(base_value A).symm.trans e⟩

/-- The colimit lives in the full perfect subcategory. The ambient
cocone is recovered on all mixed cells, including higher coherences. -/
theorem perfect_diagram (hx : Good X) (e : (D ≫ incP k).app _ (extra star) = edge f) :
    ∃ (z : ConeData D 0) (g : X ⟶ piece f), IsColimitVertex D z ∧
      IsColimitVertex (D ≫ incP k) (postCone (incP k) z) ∧
      (incP k).app _ z.tip = Right.point (piece f) ∧
      (incP k).app _ (Transfer.leg star z) = edge g ∧ Nonempty (Homotopy g (onto f)) := by
  have hy := perfect (coherent_witness _ e) hx
  obtain ⟨y,g,t,l,w,r⟩ := supplied _ e
  have h : (incP k).app _ (PerfectNerve.object hy) = y.tip :=
    (show (incP k).app _ (PerfectNerve.object hy) = Right.point (piece f) from
      simplicialNerveVertices.injective rfl).trans l.symm
  obtain ⟨z,a,_,b⟩ := reflect PerfectNerve.embedding y h t
  subst y
  exact ⟨z,g,a,t,l,w,r⟩

/-- The hypothesis here is a simplicial map on the entire indexing nerve. -/
theorem walking_colimit : Assembly.HasColimit D := by
  obtain ⟨X,f,hx,e⟩ := generator D
  obtain ⟨z,_,a,_⟩ := perfect_diagram D hx e
  exact ⟨z,a⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
