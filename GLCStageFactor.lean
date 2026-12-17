import GLCStageStrict

/-! # Factorization from perfect sources and the explicit equality test -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "c" => ComplexShape.up ℤ
local notation "M" => Mod k
local notation "q" => HomotopyCategory.quotient M c
local notation "Q" => DerivedCategory.Q (C := M)
local notation "Qh" => DerivedCategory.Qh (C := M)
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
variable {A : CochainComplex (ModuleCat.{u} k) ℤ}

theorem factor_class (a : PerfectNerve.Good A) (f : (q).obj A ⟶ (q).obj X) :
    ∃ s, ∃ g : (q).obj A ⟶ (q).obj ((stages X).obj s),
      g ≫ (q).map ((comparison X).ι.app s) = f := by
  letI := quotient_sums (k := k) (vectors X)
  let e := HomotopyCategory.isoOfHomotopyEquiv (fieldCohomologyModelHomotopyEquiv X)
  obtain ⟨s,g,r⟩ := factor q (fieldBasisCofanIsColimit (basis X))
    (support (vectors X) a) (f ≫ e.inv)
  refine ⟨s,g,?_⟩
  change g ≫ (q).map ((splitCocone X).ι.app s ≫ fieldCohomologyModelMap X) = f
  rw [Functor.map_comp,← assoc]
  change g ≫ (q).map ((splitCocone X).ι.app s) = _ at r
  rw [r]
  exact (assoc _ _ e.hom).trans (by rw [e.inv_hom_id,comp_id])

theorem factor_homotopy (a : PerfectNerve.Good A) (f : A ⟶ X) :
    ∃ s, ∃ g : A ⟶ (stages X).obj s,
      Nonempty (Homotopy (g ≫ (comparison X).ι.app s) f) := by
  obtain ⟨s,g,e⟩ := factor_class X a ((q).map f)
  obtain ⟨g,rfl⟩ := (q).map_surjective g
  exact ⟨s,g,⟨HomotopyCategory.homotopyOfEq _ _ (((q).map_comp _ _).trans e)⟩⟩

theorem factor_strict (a : PerfectNerve.Good A) (ha : Flat A) (f : A ⟶ model X) :
    ∃ s, ∃ g : A ⟶ (stages X).obj s, g ≫ (splitCocone X).ι.app s = f := by
  obtain ⟨s,g,⟨r⟩⟩ := factor_homotopy X a (f ≫ fieldCohomologyModelMap X)
  have t := rigid ha (show Flat (model X) from fun _ _ => rfl)
    (r.compRight (fieldCohomologyModelProjection X))
  change (g ≫ (splitCocone X).ι.app s ≫ fieldCohomologyModelMap X) ≫ _ = _ at t
  have l : fieldCohomologyModelMap X ≫ fieldCohomologyModelProjection X = 𝟙 (model X) :=
    fieldCohomologyModelMap_projection X
  erw [assoc,assoc,assoc,l,comp_id,comp_id] at t
  exact ⟨s,g,t⟩

/-- For bounded finite-dimensional terms, factor the underlying graded map
first. The retraction of the stage inclusion detects the chain map law. -/
theorem factor_bounded (a : BoundedFiniteFieldGrading A.X) (f : A ⟶ model X) :
    ∃ s, ∃ g : A ⟶ (stages X).obj s, g ≫ (splitCocone X).ι.app s = f := by
  let L := zeroDifferentialComplex A.X
  let v : L ⟶ model X := {
    f := f.f
    comm' := fun i j _ => by
      change _ ≫ 0 = 0 ≫ _
      rw [comp_zero,zero_comp] }
  obtain ⟨s,g,r⟩ := factor_strict X (A := L) (boundedFiniteFieldCohomology _ a)
    (fun _ _ => rfl) v
  let u := (splitCocone X).ι.app s
  let b := retract _ (fieldBasisCofanIsColimit (basis X)) s
  have h : u ≫ b = 𝟙 _ := split _ (fieldBasisCofanIsColimit (basis X)) _
  have e (j : ℤ) : g.f j ≫ u.f j = f.f j :=
    congrArg (fun m : L ⟶ model X => m.f j) r
  refine ⟨s,{ f := g.f, comm' := ?_ },HomologicalComplex.Hom.ext (funext e)⟩
  intro i j _
  have t : u.f j ≫ b.f j = 𝟙 _ := congrArg (fun m => HomologicalComplex.Hom.f m j) h
  have w : g.f i ≫ ((stages X).obj s).d i j ≫ u.f j = A.d i j ≫ g.f j ≫ u.f j := by
    rw [← u.comm,← assoc,e,e]
    exact f.comm i j
  have y := congrArg (· ≫ b.f j) w
  simpa only [assoc,t,comp_id] using y

variable {s t : Finset (vectors X)}

theorem eventual_class (f : (q).obj A ⟶ (q).obj ((stages X).obj s))
    (g : (q).obj A ⟶ (q).obj ((stages X).obj t)) :
    f ≫ (q).map ((comparison X).ι.app s) = g ≫ (q).map ((comparison X).ι.app t) ↔
    f ≫ (q).map ((stages X).map (left s t)) = g ≫ (q).map ((stages X).map (right s t)) := by
  letI := fieldCohomologyModelMap_quasiIso X
  letI := fieldQuasiIso_homotopyCategory_isIso (fieldCohomologyModelMap X)
  change f ≫ (q).map ((splitCocone X).ι.app s ≫ fieldCohomologyModelMap X) =
    g ≫ (q).map ((splitCocone X).ι.app t ≫ fieldCohomologyModelMap X) ↔ _
  rw [Functor.map_comp,Functor.map_comp,← assoc,← assoc,cancel_mono]
  exact eventual q (fieldBasisCofanIsColimit (basis X)) f g

theorem eventual_homotopy (f : A ⟶ (stages X).obj s) (g : A ⟶ (stages X).obj t) :
    Nonempty (Homotopy (f ≫ (comparison X).ι.app s) (g ≫ (comparison X).ι.app t)) ↔
    Nonempty (Homotopy (f ≫ (stages X).map (left s t)) (g ≫ (stages X).map (right s t))) := by
  have eq {B : CochainComplex (ModuleCat.{u} k) ℤ} (u v : A ⟶ B) :
      Nonempty (Homotopy u v) ↔ (q).map u = (q).map v :=
    ⟨fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy u v h,
     fun e => ⟨HomotopyCategory.homotopyOfEq u v e⟩⟩
  simp only [eq,Functor.map_comp]
  exact eventual_class X ((q).map f) ((q).map g)

end GLCFoundations.FieldStages
