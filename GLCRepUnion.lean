import GLCRepDiagram
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
open CategoryTheory.Category
open Mapping (maps Space total leg erasedColimit erased compareMap)
open ConeTrack (rightMaps rightIso)
variable (A : Ch k)

theorem family_eventual {b c : Finset (vectors X)}
    (x : ((diagram X A).obj b).obj t) (y : ((diagram X A).obj c).obj t) :
    (embedAt X A b).app t x = (embedAt X A c).app t y ↔
      ((diagram X A).map (FieldStages.left b c)).app t x = ((diagram X A).map (FieldStages.right b c)).app t y := by
  rw [← compatible X A (FieldStages.left b c),← compatible X A (FieldStages.right b c)]
  have inj (a : Finset (vectors X)) : Function.Injective ((embedAt X A a).app t) :=
    Function.LeftInverse.injective
      (show Function.LeftInverse ((projectAt X A a).app t) ((embedAt X A a).app t) from
        fun z => congrFun (NatTrans.congr_app (retract_at X A a) t) z)
  exact @Function.Injective.eq_iff _ _ _ (inj _)
    (((diagram X A).map (FieldStages.left b c)).app t x)
    (((diagram X A).map (FieldStages.right b c)).app t y)

/-- The ordinary simplicial-set colimit of the genuine right mapping spaces.
No finiteness on A is needed for this identification of the domain. -/
def familyColimit : IsColimit (familyCocone X A) := by
  apply evaluationJointlyReflectsColimits
  intro t
  let F := diagram X A ⋙ (evaluation _ _).obj t
  refine Nonempty.some ((Types.isColimit_iff_bijective_desc _).mpr ?_)
  constructor
  · intro x y
    obtain ⟨b,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨c,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    have h : F.map (FieldStages.left b c) f = F.map (FieldStages.right b c) g :=
      (family_eventual X A (t := t) (b := b) (c := c) f g).mp e
    exact (Types.Quot.map_ι (F := F) (f := FieldStages.left b c) f).symm.trans
      ((congrArg (Types.Quot.ι F _) h).trans (Types.Quot.map_ι (F := F) (f := FieldStages.right b c) g))
  intro z
  obtain ⟨b,h⟩ := family_support X A (t := t) z
  exact ⟨Types.Quot.ι F b ((projectAt X A b).app t z),h⟩

abbrev send {Y Z : Ch k} (f : Y ⟶ Z) := ((maps A) ⋙ forgetToSSet k).map f

abbrev applyApex : unionSpace X A ⟶ Space A X :=
  underlyingMap (compareMap X A) ≫ send A (fieldCohomologyModelMap X)

def induced : families X A ⟶ rightMaps k X A :=
  Right.model.{u,u+1}.map (applyApex X A) ≫ (rightIso k X A).inv

theorem on_stage (b : Finset (vectors X)) :
    put X A b ≫ applyApex X A = send A ((FieldStages.comparison X).ι.app b) := by
  rw [applyApex,← assoc]
  have h : put X A b ≫ underlyingMap (compareMap X A) = send A (Mapping.inc X b) :=
    congrArg (fun m => underlyingMap m) (Mapping.compare_leg X b)
  rw [h,send,send,← CategoryTheory.Functor.map_comp]
  rfl

theorem induced_leg (b : Finset (vectors X)) :
    embedAt X A b ≫ induced X A = (outgoing A).map ((FieldStages.comparison X).ι.app b) := by
  rw [embedAt,induced,assoc,← assoc (Right.model.map _),← Right.model.map_comp,on_stage]
  rfl

theorem prescribed (b : Finset (vectors X)) :
    embedAt X A b ≫ induced X A = Right.whisker (𝟙 A) ((FieldStages.comparison X).ι.app b) := by
  rw [induced_leg,whiskering]

end GLCFoundations.FieldStages.Weights.Presentation
