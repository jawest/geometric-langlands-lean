import GLCIdemFinal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}

variable (p : X ⟶ X) (h : p ≫ p = p)

theorem repeated (i j : ℕ) (w : i ≤ j) :
    (Functor.ofSequence (repeatMap p)).map (homOfLE w) =
    (index ⋙ action p h).map (homOfLE w) := by
  induction j, w using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl i) = 𝟙 i from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    rfl
  | succ j w ih =>
    have d : homOfLE (Nat.le.step w) = homOfLE w ≫ homOfLE (Nat.le_succ j) :=
      Subsingleton.elim _ _
    rw [d,Functor.map_comp,Functor.map_comp,ih,Functor.ofSequence_map_homOfLE_succ]
    have q : (index ⋙ action p h).map (homOfLE (Nat.le_succ j)) = p := by
      rw [Functor.comp_map,index_strict (Nat.lt_succ_self j),action_e]
    rw [q]

theorem functor_eq : index ⋙ action p h = Functor.ofSequence (repeatMap p) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j g
  rw [eqToHom_refl]
  erw [Category.id_comp,Category.comp_id]
  exact (repeated p h i j (leOfHom g)).symm

/-- Equality on every ordinal simplex, including degeneracies. -/
theorem restrict_eq : along ≫ diagram p h = extended (repeatMap p) := by
  apply NatTrans.ext
  funext t a
  exact congrArg (fun F : ℕ ⥤ Ch k => strict (a.down ⋙ F)) (functor_eq p h)

theorem generator_value (i : ℕ) :
    (along ≫ diagram p h).app _ (inclusion.app _ (generator i)) = edge p := by
  have q := restriction (repeatMap p)
  rw [restrict_eq]
  exact (congrFun (NatTrans.congr_app q (op ⦋1⦌)) (generator i)).trans (sequence_gen _ _)

/-- The colimit is asserted only after restriction along the ordinal. -/
theorem sequential :
    ∃ z : (under (along ≫ diagram p h)) _⦋0⦌,
      IsColimitVertex (along ≫ diagram p h) z ∧
      z.tip = Right.point (telescope (repeatMap p)) ∧
      ∀ i, z.cells.app _ (inclusion.app _ (generator i)) = triangleAt (repeatMap p) i := by
  rw [restrict_eq]
  exact ⟨Ordinal.chosen _,Ordinal.universal _,Ordinal.tip_eq _,Ordinal.same_triangle _⟩

open CochainComplex HomComplex
theorem track (i : ℕ) :
    (simplexRead k X (telescope (repeatMap p)) 1).hom
      (Ordinal.path (repeatMap p) (Nat.le_succ i)) =
      -((Cochain.ofHom (inc (fun _ => X) i)).comp
        (mappingCone.inl (diff (repeatMap p))) (zero_add _)) := by
  rw [Ordinal.path_adjacent]
  exact Telescope.normalized (repeatMap p) i

end GLCFoundations.FieldStages.Weights.Telescope.Idem
