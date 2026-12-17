import GLCReedyStages
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)

def cylinder (i : ℕ) : disk (F i) ⟶ telescope f :=
  mappingCone.map (𝟙 (F i)) (diff f) (inc F i) (inc F i ≫ diff f) (id_comp _)

theorem cylinder_end (i : ℕ) : mappingCone.inr (𝟙 (F i)) ≫ cylinder f i =
    legMap f i - f i ≫ legMap f (i+1) := by
  have h : inc F i ≫ diff f = inc F i - f i ≫ inc F (i+1) := by
    rw [diff,Preadditive.comp_sub,comp_id,step]
  rw [cylinder,mappingCone.map,mappingCone.inr_desc,h,Preadditive.sub_comp,assoc]

def history : ∀ i, past F i ⟶ telescope f
  | 0 => 0
  | i+1 => biprod.desc (history i) (cylinder f i)

def out (i) : stage F i ⟶ telescope f := biprod.desc (history f i) (legMap f i)

theorem node_out (i) : node F i ≫ out f i = legMap f i := biprod.inr_desc _ _

theorem cell_out (i) : cell F i ≫ out f (i+1) = cylinder f i := by
  unfold cell out
  erw [assoc,biprod.inl_desc,history,biprod.inr_desc]

theorem out_step (i) : transition f i ≫ out f (i+1) = out f i := by
  apply biprod.hom_ext'
  · unfold transition out
    rw [← assoc]
    have h : biprod.inl ≫ biprod.lift (biprod.map (𝟙 (past F i)) (mappingCone.inr (𝟙 (F i))))
        (proj F i ≫ f i) = (biprod.inl : past F i ⟶ past F i ⊞ disk (F i)) ≫ biprod.inl := by
      apply biprod.hom_ext <;> simp [proj]
    erw [h,assoc,biprod.inl_desc,history,biprod.inl_desc,biprod.inl_desc]
  change node F i ≫ _ = node F i ≫ _
  rw [← assoc,attach,Preadditive.add_comp,assoc,cell_out,assoc (f i),node_out,node_out,
    cylinder_end,sub_add_cancel]

def cocone : Cocone (Functor.ofSequence (transition f)) where
  pt := telescope f
  ι := NatTrans.ofSequence (out f) fun i => by
    rw [Functor.ofSequence_map_homOfLE_succ,out_step]
    exact (comp_id _).symm

theorem out_quotient (i) :
    (Q).map (out f i) = (Q).map (proj F i) ≫ (Q).map (legMap f i) := by
  rw [← node_out f i,Functor.map_comp,← assoc,← Functor.map_comp,proj_node,id_comp]

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
