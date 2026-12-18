import GLCFilteredTower
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

open Assembly.Union
variable [IsFiltered J] (D)

/-- A sufficient condition on the indexing nerve. There is no size
restriction on each part beyond the smallness of the original category. -/
theorem coherent_of_tower (T : Tower (shape J))
    (cap : ∀ i, Nonempty (EndCap (T.dom i).ι)) :
    IsColimitVertex (nerveDiagram D) (canonical D) := by
  obtain ⟨G⟩ := T.steps (nerveDiagram D) (fun _ => piece D _)
  obtain ⟨z,h,ht,hw⟩ := G.apex_colimit
  let a := G.toUnion.app (op ⦋0⦌) z
  obtain ⟨u,i,j⟩ := Square.initial_edge h (canonical D)
  obtain ⟨f,t⟩ := Transfer.chain_of_edge (X := apex a) (Y := point D) u.tip
    ((congrArg ConeData.tip i).trans (simplicialNerveVertices.injective rfl))
    (congrArg ConeData.tip j)
  let c : Comparison D := ⟨a,h,u,i,j,f,t⟩
  exact c.iff_covered.mpr (covered_from_tower z ht hw cap c rfl)

/-- The strict filtered colimit, with its original strict triangles and
all higher cells, is a coherent colimit for countably many arrows. -/
theorem coherent [Countable (Ar J)] :
    IsColimitVertex (nerveDiagram D) (canonical D) := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat (Ar J)
  let w : Ar J ↪ ℕ := ⟨f,h⟩
  let v : J ↪ ℕ := ⟨fun i => w (label (𝟙 i)),
    fun _ _ e => congrArg Sigma.fst (w.injective e)⟩
  exact coherent_of_tower D (windows v w) (fun _ => window_cap _ _)

end GLCFoundations.FilteredField
