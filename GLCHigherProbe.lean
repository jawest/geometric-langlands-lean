import GLCHigherColimit

/-! Change probe via a chosen homotopy equivalence. The resulting
comparison is natural in the target. The splitting is objectwise. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open MonoidalCategory Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.HigherRight
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}


open FieldStages.Weights.Telescope.Compact (pull push push_id interchange)
variable {B C : Ch k} {n : ℕ}

def pre (a : A ⟶ B) (x : S B X n) : S A X n :=
  act ((simplicialMapping k).map (a.op,𝟙 X)) x

theorem pre_cls (a : A ⟶ B) (x : S B X n) :
    cls (pre a x) = (pull (n+1) a X).hom (cls x) :=
  act_cls ((simplicialMapping k).map (a.op,𝟙 X)) x

def restrictClass (a : A ⟶ B) : Classes B X n → Classes A X n :=
  Quotient.map (pre a) (by
    intro x y h
    apply (based_iff _ _).mpr
    rw [pre_cls,pre_cls,(based_iff x y).mp h])

theorem restriction (a : A ⟶ B) (x : Classes B X n) :
    classify A X n (restrictClass a x) = (pull (n+1) a X).hom (classify B X n x) := by
  induction x using Quotient.inductionOn with | _ x =>
  exact pre_cls a x

theorem restrict_add (a : A ⟶ B) (x y : Classes B X n) :
    restrictClass a (x+y) = restrictClass a x + restrictClass a y := by
  apply (classify A X n).injective
  rw [restriction,classify_add,classify_add,restriction,restriction,map_add]

private theorem cancel (a : A ⟶ B) (b : B ⟶ A) (h : Homotopy (a ≫ b) (𝟙 A))
    (x : Classes A X n) : restrictClass a (restrictClass b x) = x := by
  apply (classify A X n).injective
  rw [restriction,restriction]
  have e : pull (n+1) b X ≫ pull (n+1) a X = 𝟙 _ := by
    have g : pull (n+1) b X ≫ pull (n+1) a X = pull (n+1) (a ≫ b) X := by
      unfold pull
      simp only [← normalizedActions_mappingClass,← normalizedActions_comp,
        normalizedComp_mappingClass,id_comp]
    rw [g,pull,normalizedActions_homotopy k (n+1) h (Homotopy.refl (𝟙 X))]
    exact push_id _ _ _
  exact congrArg (fun m => ModuleCat.Hom.hom m (classify A X n x)) e

def probeIso (e : HomotopyEquiv A B) (n : ℕ) : classesFunctor B n ≅ classesFunctor A n :=
  NatIso.ofComponents (fun X => {
    hom := restrictClass e.hom
    inv := restrictClass e.inv
    hom_inv_id := funext (cancel _ _ e.homotopyInvHomId)
    inv_hom_id := funext (cancel _ _ e.homotopyHomInvId) }) (by
      intro X Y f
      funext x
      change restrictClass e.hom (induced f x) = induced f (restrictClass e.hom x)
      apply (classify A Y n).injective
      rw [restriction,natural,natural,restriction]
      exact congrArg (fun m => ModuleCat.Hom.hom m (classify B X n x))
        (interchange (n+1) e.hom f))

abbrev model (A : Ch k) := zeroDifferentialComplex (fun i => A.homology i)

theorem model_finite (h : PerfectNerve.Good A) :
    BoundedFiniteFieldGrading (model A).X := h

def replaceIso (A : Ch k) (n : ℕ) : classesFunctor A n ≅ classesFunctor (model A) n :=
  probeIso (fieldCohomologyModelHomotopyEquiv A) n

theorem via_replacement {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Ch k) (n : ℕ) (a : PerfectNerve.Good A) :
    PreservesColimit D (classesFunctor A n) := by
  have h : PerfectNerve.Good (model A) :=
    boundedFiniteFieldCohomology _ (model_finite a)
  letI : PreservesColimit D (classesFunctor (model A) n) :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D) (loopColimit D n h)
  exact preservesColimit_of_natIso D (replaceIso A n).symm

end GLCFoundations.FilteredField.HigherRight
