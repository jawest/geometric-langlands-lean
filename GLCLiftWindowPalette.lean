import GLCLiftWindowTile
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)

/-- The walking isomorphism, as distinguished from the ordered interval. -/
inductive Shade : Type u where
  | mark (b : Fin 2)

def color : Shade.{u} → Fin 2
  | .mark b => b

instance palette : SmallCategory Shade.{u} where
  Hom _ _ := PUnit.{u+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance thin (x y : Shade.{u}) : Subsingleton (x ⟶ y) := by
  change Subsingleton PUnit.{u+1}
  infer_instance

instance directed : IsFiltered Shade.{u} where
  nonempty := ⟨.mark 0⟩
  cocone_objs _ _ := ⟨.mark 0,PUnit.unit,PUnit.unit,trivial⟩
  cocone_maps _ _ _ _ := ⟨.mark 0,PUnit.unit,rfl⟩

abbrev Walk (J : Type u) := J × Shade.{u}
def rail (J : Type u) [PartialOrder J] (b : Fin 2) : J ⥤ Walk J where
  obj j := (j,.mark b)
  map f := (f,PUnit.unit)

instance railFinal [IsFiltered J] (b : Fin 2) : (rail J b).Final := by
  apply CategoryTheory.Functor.final_of_exists_of_isFiltered
  · intro a
    exact ⟨a.1,⟨(𝟙 _,PUnit.unit)⟩⟩
  intro a i f g
  exact ⟨i,𝟙 i,Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

abbrev forgetShade (J : Type u) [PartialOrder J] :=
  act (CategoryTheory.Prod.fst J Shade.{u})

def tone (z : (shape (Walk J)).obj t) (i : Fin (t.unop.len+1)) :=
  color (z.down.obj i).2

def ordered (J : Type u) [PartialOrder J] : (shape (Walk J)).Subcomplex where
  obj _ z := Monotone (tone z)
  map θ _ h _ _ e := h (θ.unop.toOrderHom.monotone e)

def time (z : (shape (Walk J)).obj t) (h : z ∈ (ordered J).obj t) : t.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨tone z,h⟩

def topAt (i : J) : Down i := ⟨i,le_rfl⟩
def terminal (i : J) : IsTerminal (topAt i) :=
  IsTerminal.ofUniqueHom (fun x => homOfLE x.property) (fun _ _ => Subsingleton.elim _ _)

def vertical (i : J) (b : Fin 2) : Box J _⦋1⦌ :=
  (interval (𝟙 i),ULift.up (tint (SimplexCategory.const ⦋0⦌ ⦋1⦌ b) 0))

def Marked (H : Box J ⟶ S) := ∀ i : J, Witness S (H.app _ (vertical i 1))

theorem marked_zero (H : Box J ⟶ S) (i : J) :
    Witness S (H.app _ (vertical i 0)) := by
  have e : vertical i 0 = (Box J).σ 0 ((endpoint _ 0).app _ (vertex i)) := by
    refine Prod.ext (ULift.ext _ _ (nerve.σ₀_mk₀_eq i).symm) ?_
    apply ULift.ext
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  rw [e]
  change Witness S (H.app _ ((Box J).map (SimplexCategory.σ (0 : Fin 1)).op _))
  rw [FunctorToTypes.naturality]
  exact Capped.identity _

theorem primary [SSet.Quasicategory S] (H : Box J ⟶ S) (h : Marked H)
    (y : ComposableArrows J 0) (b : ⦋0⦌ ⟶ ⦋1⦌) :
    IsColimitVertex _ (tile H b y le_rfl) := by
  apply (ChartColimit.terminal_test (ChartColimit.normal (terminal (y.obj 0))) _).mpr
  have e : paint b (ComposableArrows.mk₀ (topAt (y.obj 0))) y le_rfl =
      vertical (y.obj 0) (val b 0) := by
    have eq : SimplexCategory.const ⦋0⦌ ⦋1⦌ (val b 0) = b := by
      ext i : 3;fin_cases i;rfl
    unfold vertical
    rw [eq]
    exact Prod.ext (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      (Subsingleton.elim _ _))) rfl
  change Witness S (H.app _ (paint b (ComposableArrows.mk₀ (topAt (y.obj 0))) y le_rfl))
  rw [e]
  generalize val b 0 = a
  fin_cases a
  · exact marked_zero H _
  exact h _

end GLCFoundations.LiftWindow
