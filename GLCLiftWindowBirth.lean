import GLCLiftWindowCompare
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

/-- Canonical graded diagram, with the actual homology maps on arrows. -/
abbrev graded (D : C ⥤ Ch k) := ApexSplit.strict (nerveDiagram D)

theorem read {x y : C} (f : x ⟶ y) :
    (graded D).map f = sec (D.obj x) ≫ D.map f ≫ pr (D.obj y) := by
  change reduced (Wide.along (nerveDiagram D) f) = _
  rw [ReturnWindow.strictEdge]
  rfl

theorem actual {x y : C} (f : x ⟶ y) (n : ℤ) :
    ((graded D).map f).f n = homologyMap (D.map f) n := by
  rw [read]
  exact component _ _

theorem proj_quasi (X : Ch k) : QuasiIso (pr X) := by
  haveI : QuasiIso (sec X) := fieldCohomologyModelMap_quasiIso _
  rw [← quasiIso_iff_comp_left (sec X),ApexSplit.retract]
  infer_instance

/-- Each summand has a first stage with compatible arrows to all stages
where it occurs. This condition involves only the label functor. -/
structure Birth (L : C ⥤ Finset I₀) where
  atStage : I₀ → C
  mem : ∀ i, i ∈ L.obj (atStage i)
  reach : ∀ (x : C) (i : L.obj x), atStage i.val ⟶ x
  law : ∀ {x y : C} (f : x ⟶ y) (i : L.obj x),
    reach x i ≫ f = reach y ⟨i.val,leOfHom (L.map f) i.property⟩

def single (I₀ : Type u) : Birth (𝟭 (Finset I₀)) where
  atStage i := {i}
  mem _ := Finset.mem_singleton_self _
  reach _ i := homOfLE (Finset.singleton_subset_iff.mpr i.property)
  law _ _ := Subsingleton.elim _ _

variable (b : Birth L) (a : L ⋙ FieldStages.diagram F ⟶ graded D)

def generator (i : I₀) : F i ⟶ D.obj (b.atStage i) :=
  FieldStages.leg F _ ⟨i,b.mem i⟩ ≫ a.app (b.atStage i) ≫ sec _

def lift : L ⋙ FieldStages.diagram F ⟶ D where
  app x := Sigma.desc (f:=FieldStages.family F (L.obj x))
    (fun i => generator b a i.val ≫ D.map (b.reach x i))
  naturality := by
    intro x y f
    apply Sigma.hom_ext
    intro i
    change FieldStages.leg F (L.obj x) i ≫
      (FieldStages.diagram F).map (L.map f) ≫ _ = FieldStages.leg F _ i ≫ _ ≫ _
    rw [← assoc,FieldStages.transition,← assoc]
    simp only [FieldStages.leg,Sigma.ι_desc,assoc,← D.map_comp,b.law]

theorem projection (x : C) : (lift b a).app x ≫ pr (D.obj x) = a.app x := by
  apply Sigma.hom_ext
  intro i
  let f := b.reach x i
  let t := b.atStage i.val
  let j : L.obj t := ⟨i.val,b.mem i.val⟩
  have w : (FieldStages.diagram F).map (L.map f) ≫ a.app x =
      a.app t ≫ (graded D).map f := a.naturality f
  have r := congrArg (fun g => FieldStages.leg F (L.obj t) j ≫ g) w
  dsimp only at r
  rw [← assoc,FieldStages.transition,read] at r
  rw [← assoc]
  simp only [lift,Sigma.ι_desc,generator,assoc]
  exact r.symm

end GLCFoundations.LiftWindow
