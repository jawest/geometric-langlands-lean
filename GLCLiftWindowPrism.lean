import GLCLiftWindowCriterion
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
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}
variable {C B : Type u} [SmallCategory C] [SmallCategory B] {I₀ : Type u}
variable {D E : C ⥤ Ch k} {L : C ⥤ Finset I₀} {F : I₀ → Ch k}
open ApexSplit (pr sec)
open FieldStages (model)

variable (H : Box C ⟶ ambient k)

/-- A supplied homotopy coherent transformation, with no naturality
equation between strict chain maps required. -/
def Vertical := ∀ i : C, Witness (ambient k) (H.app (op ⦋1⦌)
  (interval (𝟙 i),ULift.up (𝟙 ⦋1⦌)))

theorem restrictMarked (h : Vertical H) (R : J ⥤ C) :
    Marked ((act R ▷ I) ≫ H) := by
  intro i
  change Witness (ambient k) (H.app (op ⦋1⦌) ((act R).app _ (interval (𝟙 i)),
    ULift.up (tint (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0)))
  have e : tint (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0 = 𝟙 ⦋1⦌ := by
    ext a : 3;fin_cases a <;> rfl
  rw [ReturnWindow.onArrow,R.map_id,e]
  exact h _

theorem prism_iff [IsFiltered C] (h : Vertical H) :
    Preserved (endpoint _ 0 ≫ H) A ↔ Preserved (endpoint _ 1 ≫ H) A := by
  obtain ⟨o⟩ := (IsFiltered.nonempty : Nonempty C)
  have f : ReturnWindow.Extendible (o:=o) (fun _ _ => True) :=
    fun i _ => ⟨i,𝟙 _,trivial⟩
  let R := ReturnWindow.net f
  letI : R.Final := ReturnWindow.final f
  rw [restrict_iff R,restrict_iff R (endpoint _ 1 ≫ H)]
  exact along (restrictMarked H h R)

theorem via_graded [IsFiltered C] [L.Final]
    (a : L ⋙ FieldStages.diagram F ≅ graded D)
    (h : Vertical H) (e : endpoint _ 1 ≫ H = nerveDiagram (graded D))
    (p : PerfectNerve.Good A) :
    Preserved (endpoint _ 0 ≫ H) A := by
  rw [prism_iff H h,e]
  exact (compare a.hom (fun _ => inferInstance)).mp (split p)

end GLCFoundations.LiftWindow
