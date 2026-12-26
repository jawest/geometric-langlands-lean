import GLCTrackTetra
import GLCDgConeContractibility

/-! Attach the contractible cone of an invertible arrow to the last
vertex. The added term in the second short edge requires an actual
coherent correction. The projection kills the full correction. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T U P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

namespace Example
open Preadditive HomologicalComplex
variable (f : A ⟶ B)
abbrev top := B ⊞ mappingCone f
abbrev proj : top f ⟶ B := biprod.fst
abbrev short : B ⟶ top f := biprod.inl + mappingCone.inr f ≫ biprod.inr
abbrev long : A ⟶ top f := f ≫ biprod.inl

theorem project_short : short f ≫ proj f = 𝟙 B := by
  simp [short,proj]

theorem project_long : long f ≫ proj f = f := by
  simp [long,proj]

abbrev N := mappingModule k A (top f)

def bridge : Track f (short f) (long f) where
  path := assigned k (top f) f biprod.inr +
    ((N f).σ 0).hom ((vertexHomEquiv k _ _).symm (long f))
  src := by
    have h := congrArg (fun m => ModuleCat.Hom.hom m ((vertexHomEquiv k _ _).symm (long f)))
      ((N f).δ_comp_σ_succ (i:=(0 : Fin 1)))
    rw [map_add,(assigned_faces _ _ _ _).1,zero_add]
    exact h
  tgt := by
    have h := congrArg (fun m => ModuleCat.Hom.hom m ((vertexHomEquiv k _ _).symm (long f)))
      ((N f).δ_comp_σ_self (i:=(0 : Fin 1)))
    change ((N f).δ 0).hom (((N f).σ 0).hom ((vertexHomEquiv k _ _).symm (long f))) =
      (vertexHomEquiv k _ _).symm (long f) at h
    rw [map_add,(assigned_faces _ _ _ _).2]
    unfold short
    rw [comp_add,map_add]
    exact (congrArg (_ + ·) h).trans (add_comm _ _)

theorem value :
    (bridge f).read =
      (mappingCone.inl f).comp (Cochain.ofHom (biprod.inr : mappingCone f ⟶ top f))
        (add_zero _) := by
  unfold Track.read bridge
  dsimp only
  rw [map_add,assigned_read,simplexRead_degenerate,add_zero]

theorem erased : (bridge f).read.comp (Cochain.ofHom (proj f)) (add_zero _) = 0 := by
  rw [value]
  ext i j h
  rw [Cochain.comp_v _ _ _ i j j h (add_zero _),
    Cochain.comp_v _ _ _ i j j h (add_zero _)]
  simp [proj,← HomologicalComplex.comp_f]

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k

theorem tetra :
    let t := (bridge f).cone (proj f)
    (mappingNerve k).δ 3 t = (bridge f).simplex ∧
    (mappingNerve k).δ 0 t = triangle (short f) (proj f) ∧
    (mappingNerve k).δ 1 t = triangle (long f) (proj f) ∧
    (mappingNerve k).δ 2 t = triangle f (𝟙 B) := by
  have h := (bridge f).sides (proj f)
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rw [(bridge f).strict_of_zero _ (by rw [project_short,project_long,comp_id]) (erased f),
    project_short]

def equiv [IsIso f] : HomotopyEquiv (top f) B where
  hom := proj f
  inv := biprod.inl
  homotopyInvHomId := Homotopy.ofEq biprod.inl_fst
  homotopyHomInvId := by
    let h := ((cone_contractible_iff_isIso_quotient_map f).mpr inferInstance).some
    have ht := (h.symm.compLeft (biprod.snd : top f ⟶ _)).compRight
      (biprod.inr : _ ⟶ top f)
    simpa only [comp_zero, zero_comp, Category.comp_id, add_zero, biprod.total] using
      (Homotopy.refl ((biprod.fst : top f ⟶ B) ≫ biprod.inl)).add ht

end Example
end GLCFoundations.FilteredField.CoherentThree
