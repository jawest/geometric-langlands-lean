import GLCUnionTest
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

abbrev disk (B : Ch k) := mappingCone (𝟙 B)

/-- Retain one contractible cylinder coordinate per earlier arrow. -/
def past (F : ℕ → Ch k) : ℕ → Ch k
  | 0 => 0
  | i+1 => past F i ⊞ disk (F i)

abbrev stage (F : ℕ → Ch k) (i : ℕ) := past F i ⊞ F i
abbrev proj (F : ℕ → Ch k) (i : ℕ) : stage F i ⟶ F i := biprod.snd
abbrev node (F : ℕ → Ch k) (i : ℕ) : F i ⟶ stage F i := biprod.inr
abbrev cell (F : ℕ → Ch k) (i : ℕ) : disk (F i) ⟶ stage F (i+1) :=
  biprod.inr (X := past F i) ≫ biprod.inl

def transition (i : ℕ) : stage F i ⟶ stage F (i+1) :=
  biprod.lift (biprod.map (𝟙 (past F i)) (mappingCone.inr (𝟙 (F i)))) (proj F i ≫ f i)

theorem project_step (i : ℕ) :
    transition f i ≫ proj F (i+1) = proj F i ≫ f i := biprod.lift_snd _ _

theorem attach (i : ℕ) :
    node F i ≫ transition f i = mappingCone.inr (𝟙 (F i)) ≫ cell F i +
      f i ≫ node F (i+1) := by
  apply biprod.hom_ext
  · simp [transition,node,cell,Preadditive.add_comp];erw [biprod.inl_fst,comp_id]
  · simp [transition,node,cell,proj,Preadditive.add_comp];erw [biprod.inl_snd,comp_zero]

theorem mono_step (i : ℕ) : Mono (transition f i) := by
  have hm : Mono (mappingCone.inr (𝟙 (F i))) := mono_of_mono_f _ fun p =>
    mono_of_mono_fac (mappingCone.inr_f_snd_v _ p)
  have e : transition f i ≫ biprod.fst =
      biprod.map (𝟙 (past F i)) (mappingCone.inr (𝟙 (F i))) := biprod.lift_fst _ _
  exact mono_of_mono_fac e

def projection : Functor.ofSequence (transition f) ⟶ Functor.ofSequence f :=
  NatTrans.ofSequence (proj F) (fun i => by
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ,project_step])

theorem empty_disk (A : Ch k) : IsZero ((Q).obj (disk A)) := by
  rw [disk,HomotopyCategory.isZero_quotient_obj_iff,cone_contractible_iff_isIso_quotient_map]
  infer_instance

theorem empty_past (F : ℕ → Ch k) (i : ℕ) : IsZero ((Q).obj (past F i)) := by
  induction i with
  | zero => exact (Q).map_isZero (isZero_zero _)
  | succ i ih =>
    rw [past,IsZero.iff_id_eq_zero,← (Q).map_id,← biprod.total,Functor.map_add,
      Functor.map_comp,Functor.map_comp,ih.eq_of_src ((Q).map biprod.inl) 0,
      (empty_disk _).eq_of_src ((Q).map biprod.inr) 0,comp_zero,comp_zero,zero_add]

theorem proj_node (F : ℕ → Ch k) (i : ℕ) :
    (Q).map (proj F i ≫ node F i) = 𝟙 _ := by
  unfold stage proj node
  rw [← (Q).map_id,← biprod.total,Functor.map_add,Functor.map_comp,Functor.map_comp,
    (empty_past F i).eq_of_src ((Q).map biprod.inl) 0,comp_zero,zero_add]

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
