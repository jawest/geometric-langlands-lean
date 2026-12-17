import GLCStraightUnion
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}

theorem restrict_comp (f : X ⟶ Y) (g : P ⟶ X) (T : SSet.{u}) :
    Spaces.restrict f T ≫ Spaces.restrict g T = Spaces.restrict (g ≫ f) T := by
  apply read_inj
  rw [read_restrict,read,read,Spaces.restrict,Spaces.restrict,
    MonoidalClosed.uncurry_pre,MonoidalClosed.uncurry_pre]
  rfl

/-- Restrict a map on the union, giving constant adjacent tracks. -/
def includeMap (c : Cocone D) (Y : SSet.{u}) : maps c.pt Y ⟶ families D Y :=
  pack (Z := fun i => maps (D.obj i) Y) (tower D Y)
    (fun i => fst _ ≫ Spaces.restrict (c.ι.app i) Y) (fun i => by
      change Spaces.restrict (c.ι.app i) Y =
        Spaces.restrict (c.ι.app (i+1)) Y ≫ Spaces.restrict (step D i) Y
      rw [restrict_comp,step,c.w])

theorem watch_include (a : P ⟶ maps c.pt Y) (i : ℕ) :
    watch (a ≫ includeMap c Y) i = fst P ≫ a ≫ Spaces.restrict (c.ι.app i) Y := by
  rw [watch_pre,includeMap,watch_pack]
  rfl

theorem leg_include (a : P ⟶ maps c.pt Y) (i : ℕ) :
    leg (a ≫ includeMap c Y) i = a ≫ Spaces.restrict (c.ι.app i) Y := by
  rw [leg,watch_include]
  rfl

theorem include_mono (hc : IsColimit c) (Y : SSet.{u}) : Mono (includeMap c Y) := by
  constructor
  intro P a b e
  apply joint hc
  intro i
  rw [← leg_include,← leg_include,e]

theorem strict_desc (hc : IsColimit c) (a : P ⟶ families D Y) (h : Strict a) :
    descend hc a h ≫ includeMap c Y = a := by
  apply family_ext
  intro i
  rw [watch_include,descend_leg,h i]

theorem strict_image (c : Cocone D) (Y : SSet.{u}) :
    Strict ((Spaces.image (includeMap c Y)).ι ≫ 𝟙 _) := by
  apply (strict_iff _ _).mpr
  intro i t x j
  obtain ⟨x,y,rfl⟩ := x
  have e := watch_include (c := c) (Y := Y) (𝟙 _) i
  rw [Category.id_comp] at e
  have h := watch_pre (includeMap c Y) (𝟙 _) i
  rw [Category.comp_id,e] at h
  exact (congrFun (NatTrans.congr_app h t) (y,j)).symm.trans
    (congrFun (NatTrans.congr_app h t) (y,clock t 0))

/-- Strong deformation retraction onto maps from the union, relative
to the entire image, for every Kan target. -/
theorem deformation (hc : IsColimit c) (mono : ∀ i, Mono (step D i))
    (Y : SSet.{u}) [SSet.KanComplex Y] :
    ∃ (s : families D Y ⟶ maps c.pt Y) (H : families D Y ⊗ I ⟶ families D Y),
      includeMap c Y ≫ s = 𝟙 _ ∧ endpoint _ 0 ≫ H = 𝟙 _ ∧
      endpoint _ 1 ≫ H = s ≫ includeMap c Y ∧
      includeMap c Y ▷ I ≫ H = fst _ ≫ includeMap c Y := by
  have hp (i) : HomotopicalAlgebra.Fibration (tower D Y i) := by
    letI := mono i
    exact restriction_fibration _ _
  obtain ⟨H,h0,h1,ha⟩ := relative (fun i => internal_kan (D.obj i) Y) hp _ _ (strict_image c Y)
  let s := descend hc _ h1
  have hs : s ≫ includeMap c Y = endpoint _ 1 ≫ H := strict_desc hc _ h1
  have hf : includeMap c Y ▷ I ≫ H = fst _ ≫ includeMap c Y := by
    apply NatTrans.ext
    funext t z
    let x : (Spaces.image (includeMap c Y)).obj t := ⟨_,z.1,rfl⟩
    exact (ha t x z.2).trans (congrFun (NatTrans.congr_app h0 t) x.val)
  refine ⟨s,H,?_,h0,hs.symm,hf⟩
  letI := include_mono hc Y
  apply (cancel_mono (includeMap c Y)).mp
  rw [Category.assoc,hs,Category.id_comp]
  apply NatTrans.ext
  funext t x
  exact congrFun (NatTrans.congr_app hf t) (x,clock t 1)

end GLCFoundations.Spaces.Straight
