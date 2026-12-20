import GLCApexCutSweep
import GLCMappingEdgeEquivalence
import GLCWideClasses

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ApexCut
open scoped Classical FieldStages.Weights
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights (ambient)
open Cylinder (Witness)
variable {J : Type u} {S T : SSet.{u+1}} {d : shape (Finset J) ⟶ S}

section Algebra
variable {C : Type*} [Category C] {F : Finset J ⥤ C} {c : Cocone F}

/-- Invert the maps from the least object to build the returning cocone. -/
theorem root_iso (h : ∀ i, IsIso (F.map (start i))) (hc : IsColimit c) :
    IsIso (c.ι.app (root J)) := by
  letI (i) := h i
  let w : Cocone F := {
    pt := F.obj (root J)
    ι := {
      app i := inv (F.map (start i))
      naturality := by
        intro i j f
        change F.map f ≫ inv (F.map (start j)) = inv (F.map (start i)) ≫ 𝟙 _
        apply (cancel_epi (F.map (start i))).mp
        rw [comp_id,← assoc,← F.map_comp,show start i ≫ f = start j from Subsingleton.elim _ _,
          IsIso.hom_inv_id,IsIso.hom_inv_id] } }
  refine ⟨hc.desc w,?_,?_⟩
  · rw [hc.fac]
    change inv (F.map (start (root J))) = _
    apply (cancel_epi (F.map (start (root J)))).mp
    rw [IsIso.hom_inv_id,comp_id,show start (root J) = 𝟙 _ from Subsingleton.elim _ _,F.map_id]
  apply hc.hom_ext
  intro i
  rw [← assoc,hc.fac]
  erw [comp_id]
  change inv (F.map (start i)) ≫ c.ι.app (root J) = _
  exact (IsIso.inv_comp_eq _).mpr (c.w (start i)).symm

end Algebra

variable {k : Type u} [Field k] {g : shape (Finset J) ⟶ ambient k}
open Wide HomologicalComplex

theorem inverse_iff {e : S _⦋1⦌} :
    Witness S e ↔ Nonempty (NerveEdge.InverseTriangles e) := by
  constructor
  · rintro ⟨a,b,l,r,m,s,t⟩
    exact ⟨S.δ 0 a,a,b,⟨l,rfl,s⟩,⟨m.symm,r,t⟩⟩
  rintro ⟨w⟩
  obtain ⟨l,u,s⟩ := w.left_faces
  obtain ⟨v,r,t⟩ := w.right_faces
  exact ⟨w.left,w.right,l,r,u.trans v.symm,s,t⟩

theorem root_leg (h : Reversible g) {x : ConeData g 0} (a : IsColimitVertex _ x) :
    Witness (ambient k) (x.cells.app _ (vertex (root J))) := by
  rw [(leg_exists x _).choose_spec,inverse_iff,fieldEdge_triangles_iff k,quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply root_iso _ (classes a n)
  intro i
  have e := h i
  rw [spoke_eq,(arrow_exists _ _).choose_spec,inverse_iff,fieldEdge_triangles_iff k] at e
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp e n)

/-- Exactly one leg of the given full cone detects its universal property. -/
theorem field_test (s : Finset J) (h : Reversible (tail s g)) (x : ConeData g 0) :
    IsColimitVertex g x ↔ Witness (ambient k) (x.cells.app _ (vertex s)) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  constructor
  · intro a
    have l := root_leg h ((final_iff s g x).mp a)
    change Witness (ambient k) (x.cells.app _ ((inclusion s).app _ (vertex _))) at l
    rw [show (inclusion s).app _ (vertex (root (Outside s))) = vertex s from
      ULift.ext _ _ (ComposableArrows.ext₀ (by change add s ∅ = s;simp [add]))] at l
    exact l
  intro l
  exact marked s g x h l (𝟙 _)

/-- For field complexes the actual colimit supplies the marked leg. -/
theorem preserved (s : Finset J) (h : Reversible (tail s g))
    {x : ConeData g 0} (a : IsColimitVertex g x) [SSet.Quasicategory T] (p : ambient k ⟶ T) :
    IsColimitVertex _ (Spaces.applyCone p x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact marked s g x h ((field_test s h x).mp a) p

theorem exists_absolute (s : Finset J) (h : Reversible (tail s g)) :
    ∃ x : ConeData g 0, IsColimitVertex g x ∧
      ∀ (Y : SSet.{u+1}) [SSet.Quasicategory Y] (p : ambient k ⟶ Y),
        IsColimitVertex _ (Spaces.applyCone p x) := by
  obtain ⟨x,a⟩ := Assembly.Union.Tower.lifted_colimit g
  exact ⟨x,a,fun _ _ => preserved s h a⟩

end GLCFoundations.ApexCut
