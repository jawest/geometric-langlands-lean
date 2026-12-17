import GLCTransferComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}
open Span.Under hiding under target

variable {h : p ≫ p = p}

abbrev generatorAt (i : ℕ) : naturals.{u} _⦋1⦌ := inclusion.app _ (generator i)

theorem generator_extra (i : ℕ) : along.{u}.app _ (generatorAt i) = extra star := by
  unfold generatorAt
  rw [← Ordinal.adjacent_index]
  apply ULift.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,Category.id_comp]
  exact (index_strict (Nat.lt_succ_self i)).trans (Category.comp_id e).symm

/-- Each comparison tetrahedron has the original signed triangle on
one face and the *same* triangle of the full diagram on another. -/
theorem tetrahedra {z : ConeData (diagram p h) 0}
    {b : ConeData (extended (repeatMap p)) 1}
    (l : (under (extended (repeatMap p))).δ 1 b = signed p)
    (r : (under (extended (repeatMap p))).δ 0 b = (res p h).app _ z) (i : ℕ) :
    (ambient k).δ 3 (b.cells.app _ (generatorAt i)) = triangleAt (repeatMap p) i ∧
    (ambient k).δ 2 (b.cells.app _ (generatorAt i)) = z.cells.app _ (extra star) := by
  have j := congrFun (NatTrans.congr_app (congrArg ConeData.cells l) _) (generatorAt i)
  have q := congrFun (NatTrans.congr_app (congrArg ConeData.cells r) _) (generatorAt i)
  change (ambient k).map (both (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2))).op _ =
    Ordinal.adjacent (repeatMap p) i at j
  change (ambient k).map (both (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))).op _ =
    z.cells.app _ (along.app _ (generatorAt i)) at q
  rw [show both (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ 3 from
    by ext t : 3; fin_cases t <;> rfl,Ordinal.same_triangle] at j
  rw [show both (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ 2 from
    by ext t : 3; fin_cases t <;> rfl,generator_extra] at q
  exact ⟨j,q⟩

theorem image (p : X ⟶ X) (h : p ≫ p = p) :
    let E := under (extended (repeatMap p))
    ∃ (z : ConeData (diagram p h) 0) (f : X ⟶ Limits.image p) (b : E _⦋1⦌),
      IsColimitVertex (diagram p h) z ∧ z.tip = Right.point (Limits.image p) ∧
      leg star z = edge f ∧ Nonempty (Homotopy f (factorThruImage p)) ∧
      E.δ 1 b = signed p ∧ E.δ 0 b = (res p h).app _ z ∧
      b.tip = edge (imageEquiv p h).hom ∧ IsIso (Cylinder.classOf E b) ∧
      ∀ i, (ambient k).δ 3 (b.cells.app _ (generatorAt i)) = triangleAt (repeatMap p) i ∧
        (ambient k).δ 2 (b.cells.app _ (generatorAt i)) = z.cells.app _ (extra star) := by
  obtain ⟨z,f,b,a,t,l,g,r,s,j,v⟩ := colimit (canonical p h) h
  exact ⟨z,f,b,a,t,l,g,r,s,j,v,tetrahedra r s⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
