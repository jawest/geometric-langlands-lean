import GLCRayWall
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

/-- Split projections need not admit a natural section. -/
structure Split (D E : ℕ ⥤ SSet.{u}) where
  p : E ⟶ D
  s : ∀ i, D.obj i ⟶ E.obj i
  back : ∀ i, s i ≫ p.app i = 𝟙 _
  h : ∀ i, E.obj i ⊗ I ⟶ E.obj i
  init : ∀ i, endpoint _ 0 ≫ h i = 𝟙 _
  last : ∀ i, endpoint _ 1 ≫ h i = p.app i ≫ s i
  over : ∀ i, h i ≫ p.app i = fst _ ≫ p.app i

namespace Split
variable (R : Split D E) (Y : SSet.{u})

theorem rid (X Y : SSet.{u}) : Spaces.restrict (𝟙 X) Y = 𝟙 _ := by
  apply read_inj
  rw [← Category.id_comp (Spaces.restrict _ _),read_restrict]
  rfl

abbrev motion (i) := vary (leg (𝟙 (families E Y)) i) (R.h i)

theorem begin_motion (i) : endpoint _ 0 ≫ R.motion Y i = leg (𝟙 (families E Y)) i := by
  rw [motion,vary_end,R.init,rid,Category.comp_id]

theorem fixed_motion (i) : Fixed (Spaces.image (pull R.p Y)) (R.motion Y i) := by
  have e : pull R.p Y ▷ I ≫ R.motion Y i =
      fst _ ≫ leg (𝟙 (families D Y)) i ≫ Spaces.restrict (R.p.app i) Y := by
    rw [motion,vary_pre,← leg_pre,Category.comp_id,← Category.id_comp (pull R.p Y),
      leg_pull,vary_post,R.over,vary_constant]
  rintro t ⟨_,x,rfl⟩ j
  exact (congrFun (NatTrans.congr_app e t) (x,j)).trans
    (congrFun (NatTrans.congr_app e t) (x,clock t 0)).symm

theorem change_legs [SSet.KanComplex Y] :
    ∃ b : families E Y ⟶ families E Y, Hom (𝟙 _) b ∧ pull R.p Y ≫ b = pull R.p Y ∧
      ∀ i, leg b i = leg (𝟙 (families E Y)) i ≫ Spaces.restrict (R.p.app i ≫ R.s i) Y := by
  let a := 𝟙 (families E Y)
  let ends (i) : Fin 2 → (families E Y ⊗ I ⟶ maps (E.obj i) Y) :=
    Fin.cases (R.motion Y i) (fun _ => R.motion Y (i+1) ≫ tower E Y i)
  have start (i j) : endpoint _ 0 ≫ ends i j = endpoint _ j ≫ watch a i := by
    fin_cases j
    · exact R.begin_motion Y _
    exact (congrArg (fun v => v ≫ tower E Y i) (R.begin_motion Y (i+1))).trans (seam a i).symm
  let A := Spaces.image (pull R.p Y)
  have fix (i j) : Fixed A (ends i j) := by
    fin_cases j
    · exact R.fixed_motion Y _
    exact fun t x u => congrArg ((tower E Y i).app t) (R.fixed_motion Y (i+1) t x u)
  have fill (i) := by
    letI := internal_kan (E.obj i) Y
    exact move A (watch a i) (ends i) (start i) (fix i)
  choose W l e f using fill
  have sew (i) : endpoint _ 1 ≫ W i = (endpoint _ 0 ≫ W (i+1)) ≫ tower E Y i := by
    rw [e,e];rfl
  let H := pack (Z:=fun i => maps (E.obj i) Y) (tower E Y) W sew
  have u (i) : watch H i = W i := watch_pack _ _ _ _
  refine ⟨endpoint _ 1 ≫ H,⟨H, family_ext (fun i => ?_),rfl⟩,family_ext (fun i => ?_),fun i => ?_⟩
  · rw [watch_pre,u]
    exact l i
  · rw [watch_pre,watch_pre,u]
    apply NatTrans.ext
    funext t x
    have q := f i t ⟨_,x.1,rfl⟩ x.2
    have r := watch_pre (pull R.p Y) a i
    rw [show pull R.p Y ≫ a = pull R.p Y from Category.comp_id _] at r
    exact q.trans (congrFun (NatTrans.congr_app r t) x).symm
  · rw [leg_pre,leg,u,e]
    change endpoint _ 1 ≫ R.motion Y i = _
    rw [motion,vary_end,R.last]

end Split

end GLCFoundations.Spaces.Ray
