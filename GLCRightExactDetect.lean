import GLCRightExactVertex
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open Spaces.Straight
open FiniteSubcomplex (Stage)
variable [IsFiltered J] {q : Cocone D}

omit [IsFiltered J] in
/-- Strict preservation forces on-the-nose factorization of every chain map. -/
theorem strict_factor (h : IsColimit ((rights A).mapCocone q)) (f : A ⟶ q.pt) :
    ∃ r, ∃ g : A ⟶ D.obj r, g ≫ q.ι.app r = f := by
  obtain ⟨r,y,t⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) h) (name f)
  change ((rights A).map (q.ι.app r)).app _ y = name f at t
  exact ⟨r,arrowOf y,(arrow_map (q.ι.app r) y).symm.trans ((congrArg arrowOf t).trans (named f))⟩

/-- For the converse to the homotopy comparison it suffices to evaluate
one endpoint homotopy on the named vertex. -/
theorem hom_factor (h : EquivMap (comparison A D)) (f : A ⟶ FilteredField.point D) :
    ∃ r, ∃ g : A ⟶ D.obj r, Nonempty (Homotopy (g ≫ FilteredField.leg D r) f) := by
  obtain ⟨v,_,p⟩ := h
  have w := evaluate p (name f)
  obtain ⟨r,y,t⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) (collect A D)) (v.app _ (name f))
  change ((assembled A D).ι.app r).app (op ⦋0⦌) y = v.app _ (name f) at t
  change Nonempty (Homotopy (arrowOf ((comparison A D).app _ (v.app _ (name f))))
    (arrowOf (name f))) at w
  rw [named,← t] at w
  have b : (comparison A D).app _ (((assembled A D).ι.app r).app (op ⦋0⦌) y) =
      ((target A D).ι.app r).app _ y := congrFun (NatTrans.congr_app (leg_eq A D r) _) y
  rw [b] at w
  change Nonempty (Homotopy (arrowOf (((rights A).map (FilteredField.leg D r)).app _ y)) f) at w
  rw [arrow_map] at w
  exact ⟨r,arrowOf y,w⟩

theorem retract_grading {U W : ℤ → ModuleCat.{u} k}
    (g : ∀ n, U n ⟶ W n) (f : ∀ n, W n ⟶ U n)
    (h : ∀ n, g n ≫ f n = 𝟙 _) (b : BoundedFiniteFieldGrading W) :
    BoundedFiniteFieldGrading U := by
  obtain ⟨a,l,r,p⟩ := b
  refine ⟨fun n => ?_,l,r,fun n e => ?_⟩
  · letI := a n
    haveI : Mono (g n) := mono_of_mono_fac (h n)
    exact FiniteDimensional.of_injective (g n).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← h n,(p n e).eq_of_tgt (g n) 0,zero_comp]

/-- One test diagram of the original subcomplexes detects strict preservation. -/
theorem detect_strict (h : IsColimit ((rights A).mapCocone (FiniteSubcomplex.cocone A))) :
    BoundedFiniteFieldGrading A.X := by
  letI := Stage.filtered A
  obtain ⟨s,g,e⟩ := strict_factor h (𝟙 A)
  exact retract_grading g.f (FiniteSubcomplex.inc s).f
    (fun n => congrArg (fun f : A ⟶ A => f.f n) e) (FiniteSubcomplex.bounded s)

/-- The same test diagram detects perfectness up to simplicial homotopy. -/
theorem detect_perfect (h : EquivMap (comparison A (FiniteSubcomplex.diagram A))) :
    PerfectNerve.Good A := by
  letI := Stage.filtered A
  let D := FiniteSubcomplex.diagram A
  let e := (colimit.isColimit D).coconePointUniqueUpToIso (FiniteSubcomplex.ordinary A)
  obtain ⟨s,g,⟨r⟩⟩ := hom_factor h e.inv
  have p := (r.compRight e.hom).homologyMap_eq
  have w : FilteredField.leg D s ≫ e.hom = FiniteSubcomplex.inc s := colimit.ι_desc _ _
  refine retract_grading (fun n => homologyMap g n) (fun n => homologyMap (FiniteSubcomplex.inc s) n)
    (fun n => ?_) (FiniteSubcomplex.perfect s)
  have y := p n
  rw [assoc,w,e.inv_hom_id] at y
  change homologyMap (g ≫ FiniteSubcomplex.inc s) n = homologyMap (𝟙 A) n at y
  rw [homologyMap_id,homologyMap_comp] at y
  exact y

theorem strict_iff (A : Ch k) : BoundedFiniteFieldGrading A.X ↔
    ∀ (B : Type u) [SmallCategory B] [IsFiltered B] (Z : B ⥤ Ch k), PreservesColimit Z (rights A) := by
  refine ⟨fun a _ _ _ Z => preservesColimit_of_preserves_colimit_cocone (colimit.isColimit Z)
    (strictRight (colimit.isColimit Z) a),fun h => ?_⟩
  letI := Stage.filtered A
  letI := h _ (FiniteSubcomplex.diagram A)
  exact detect_strict (isColimitOfPreserves (rights A) (FiniteSubcomplex.ordinary A))

theorem perfect_iff (A : Ch k) : PerfectNerve.Good A ↔
    ∀ (B : Type u) [SmallCategory B] [IsFiltered B] (Z : B ⥤ Ch k), EquivMap (comparison A Z) := by
  refine ⟨fun a _ _ _ Z => perfect A Z a,fun h => ?_⟩
  letI := Stage.filtered A
  exact detect_perfect (h _ _)

end GLCFoundations.RightExact
