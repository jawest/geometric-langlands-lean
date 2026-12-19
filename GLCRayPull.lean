import GLCRayLegs
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

namespace Split
variable (R : Split D E) (Y : SSet.{u})

theorem vary_fixed {sNat : ℕ} (a : P ⟶ maps (D.obj sNat) Y) :
    vary (a ≫ Spaces.restrict (R.p.app sNat) Y) (R.h sNat) =
      fst P ≫ a ≫ Spaces.restrict (R.p.app sNat) Y := by
  rw [vary_post,R.over,vary_constant]

set_option maxHeartbeats 700000 in
/-- Homotopy invariance for split projections of sequences. Neither
sequence needs monic steps. The comparison has an actual left inverse. -/
theorem equivalent [SSet.KanComplex Y] : EquivMap (pull R.p Y) := by
  obtain ⟨b,h,u,fix⟩ := R.change_legs Y
  let f := pull R.p Y
  let B := families E Y
  let a (i) := leg (𝟙 B) i ≫ Spaces.restrict (R.s i) Y
  have leg_eq (i) : leg b i = a i ≫ Spaces.restrict (R.p.app i) Y := by
    rw [fix]; unfold a; rw [Category.assoc (leg _ _),restrict_comp]
  have final (i) : endpoint _ 1 ≫ watch b i =
      (a (i+1) ≫ tower D Y i) ≫ Spaces.restrict (R.p.app i) Y := by
    rw [seam,leg_eq]
    simp only [tower,step,Category.assoc,restrict_comp,R.p.naturality]
  let g (i) := watch b i ≫ Spaces.restrict (R.s i) Y
  have first (i) : endpoint _ 0 ≫ g i = a i := by
    rw [show endpoint _ 0 ≫ g i = leg b i ≫ Spaces.restrict (R.s i) Y from rfl,
      leg_eq,assoc,restrict_comp,R.back,rid,comp_id]
  have sew (i) : endpoint _ 1 ≫ g i = (endpoint _ 0 ≫ g (i+1)) ≫ tower D Y i := by
    rw [first]
    unfold g
    rw [← assoc,final,assoc _ (Spaces.restrict (R.p.app i) Y),restrict_comp,R.back,rid,comp_id]
  let G := pack (Z:=fun i => maps (D.obj i) Y) (tower D Y) g sew
  have eq (i) : watch G i = g i := watch_pack _ _ _ _
  have back : f ≫ G = 𝟙 _ := by
    apply family_ext
    intro i
    rw [watch_pre,eq]
    unfold g f
    rw [← assoc,← watch_pre,u,← Category.id_comp (pull R.p Y),watch_pull,assoc,restrict_comp,R.back,rid,comp_id]
  let v (i) := exchange B I I ≫ vary (watch b i) (R.h i)
  have pair (i) : endpoint _ 1 ≫ v i = (endpoint _ 0 ≫ v (i+1)) ≫ tower E Y i := by
    change (endpoint B 1 ▷ I) ≫ vary (watch b i) (R.h i) =
      ((endpoint B 0 ▷ I) ≫ vary (watch b (i+1)) (R.h (i+1))) ≫ tower E Y i
    rw [vary_pre,vary_pre,final,show endpoint B 0 ≫ watch b (i+1) = leg b (i+1) from rfl,
      leg_eq,R.vary_fixed,R.vary_fixed]
    simp only [tower,step,Category.assoc,restrict_comp,R.p.naturality]
  let V := pack (Z:=fun i => maps (E.obj i) Y) (tower E Y) v pair
  have line (i) : watch V i = v i := watch_pack _ _ _ _
  have endv (i j) : watch (endpoint B j ≫ V) i =
      watch b i ≫ Spaces.restrict (endpoint _ j ≫ R.h i) Y := by
    rw [watch_pre,line]
    exact vary_end (watch b i) (R.h i) j
  have hom : Hom b (G ≫ f) := by
    refine ⟨V,family_ext fun i => ?_,family_ext fun i => ?_⟩
    · rw [endv,R.init,rid,comp_id]
    unfold f
    rw [endv,R.last,watch_pull,eq]
    unfold g
    rw [assoc,restrict_comp]
  letI := families_kan E Y
  exact ⟨G,⟨fst (families D Y),rfl,back.symm⟩,h.trans hom⟩
end Split

end GLCFoundations.Spaces.Ray
