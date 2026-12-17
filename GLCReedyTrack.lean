import GLCReedyEquiv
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
open HomComplex SimplicialCategory MonoidalCategory PathExtension
open Mapping (Space)

abbrev vertex (u : A ⟶ B) := (vertexHomEquiv k A B).symm u
abbrev still (u : A ⟶ B) := ((mappingModule k A B).σ (0 : Fin 1)).hom (vertex u)

/-- Collapse the new identity cone, from the old summand to the next one. -/
def slide (i) : (mappingModule k (F i) (stage F (i+1))) _⦋1⦌ :=
  still (node F i ≫ transition f i) - ConeTrack.assigned k _ (𝟙 (F i)) (cell F i)

theorem slide_start (i) : ((mappingModule k _ _).δ 1).hom (slide f i) =
    vertex (node F i ≫ transition f i) := by
  rw [slide,map_sub,(ConeTrack.assigned_faces _ _ _ _).1,sub_zero]
  exact congrArg (fun g => ModuleCat.Hom.hom g (vertex (node F i ≫ transition f i)))
    ((mappingModule k _ _).δ_comp_σ_succ (i := (0 : Fin 1)))

theorem slide_end (i) : ((mappingModule k _ _).δ 0).hom (slide f i) =
    vertex (f i ≫ node F (i+1)) := by
  have h : ((mappingModule k _ _).δ 0).hom (still (node F i ≫ transition f i)) =
      vertex (node F i ≫ transition f i) :=
    congrArg (fun g => ModuleCat.Hom.hom g (vertex (node F i ≫ transition f i)))
      ((mappingModule k _ _).δ_comp_σ_self (i := (0 : Fin 1)))
  rw [slide,map_sub,h,(ConeTrack.assigned_faces _ _ _ _).2,id_comp,attach,vertex,map_add,
    add_sub_cancel_left]

abbrev move {A B C : Ch k} (g : B ⟶ C) (x : (mappingModule k A B) _⦋1⦌) :=
  ((FiberCone.push k A g).app (op ⦋1⦌)).hom x

theorem move_start (i) (g : stage F (i+1) ⟶ B) :
    ((mappingModule k _ _).δ 1).hom (move g (slide f i)) =
      vertex (node F i ≫ transition f i ≫ g) := by
  change (((FiberCone.push k _ g).app _ ≫ (mappingModule k _ _).δ 1).hom (slide f i)) = _
  rw [← SimplicialObject.δ_naturality,ModuleCat.hom_comp,LinearMap.comp_apply,slide_start]
  apply (vertexHomEquiv k _ _).injective
  rw [FiberCone.push,vertexHomEquiv_naturality,vertex,vertex,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,id_comp,assoc]

theorem move_read (i) (g : stage F (i+1) ⟶ B) :
    (simplexRead k _ _ 1).hom (move g (slide f i)) =
      - (mappingCone.inl (𝟙 (F i))).comp (Cochain.ofHom (cell F i ≫ g)) (add_zero _) := by
  have h := congrArg (fun u => ModuleCat.Hom.hom u (slide f i))
    (Mapping.read_push B (A := F i) g 1)
  refine h.trans ?_
  change ((simplexRead k _ _ 1).hom (slide f i)).comp (Cochain.ofHom g) (add_zero _) = _
  rw [slide,map_sub,still,simplexRead_degenerate,ConeTrack.assigned_read,zero_sub,
    Cochain.neg_comp,Cochain.comp_assoc_of_second_is_zero_cochain,← Cochain.ofHom_comp]

theorem slide_proj (i) : move (proj F (i+1)) (slide f i) = still (f i) := by
  apply ConeTrack.edge_ext
  · rw [move_start,project_step,← assoc,show node F i ≫ proj F i = 𝟙 _ from biprod.inr_snd,id_comp]
    exact (congrArg (fun g => ModuleCat.Hom.hom g (vertex (f i)))
      ((mappingModule k _ _).δ_comp_σ_succ (i := (0 : Fin 1)))).symm
  have z : cell F i ≫ proj F (i+1) = 0 := by
    unfold cell proj
    erw [assoc,biprod.inl_snd,comp_zero]
  rw [move_read,z,Cochain.ofHom_zero,Cochain.comp_zero,neg_zero,still,simplexRead_degenerate]

open Coherent (stepMap)
variable (D : naturals ⟶ ambient k)

/-- The signed coherent triangle itself, in the original mapping module. -/
theorem slide_path (i) : move (out (stepMap D) (i+1)) (slide (stepMap D) i) =
    Coherent.path D (Nat.le_succ i) := by
  apply ConeTrack.edge_ext
  · rw [move_start,out_step,node_out]
    have h := Coherent.path_start D (Nat.le_succ i)
    rw [mappingSimplicialCategory_vertex k] at h
    exact h.symm
  rw [move_read,cell_out,cylinder,mappingCone.map,mappingCone.inl_desc]
  exact (Coherent.signed_track D i).symm

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
