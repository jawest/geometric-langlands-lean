import GLCStageFactor

/-! # Detection by the finite-basis presentations in the ordinary homotopy category -/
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

abbrev fromObject (A : CochainComplex (ModuleCat.{u} k) ℤ) :=
  coyoneda.obj (Opposite.op ((q).obj A))

theorem hom_colimit (a : PerfectNerve.Good A) :
    Nonempty (IsColimit ((fromObject A).mapCocone ((q).mapCocone (comparison X)))) := by
  let D := (stages X ⋙ q) ⋙ fromObject A
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨s,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨t,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    have t' : D.map (left s t) f = D.map (right s t) g :=
      (eventual_class X (A := A) (s := s) (t := t) f g).mp e
    exact (Types.Quot.map_ι (F := D) (f := left s t) f).symm.trans
      ((congrArg (Types.Quot.ι D _) t').trans (Types.Quot.map_ι (F := D) (f := right s t) g))
  intro f
  obtain ⟨s,g,r⟩ := factor_class X a f
  exact ⟨Types.Quot.ι D s g,r⟩

/-- Factoring the identity of X through one stage up to homotopy already
forces bounded finite cohomology. -/
theorem perfect_iff_retract :
    PerfectNerve.Good X ↔ ∃ s, ∃ g : X ⟶ (stages X).obj s,
      Nonempty (Homotopy (g ≫ (comparison X).ι.app s) (𝟙 X)) := by
  refine ⟨fun h => factor_homotopy X h (𝟙 X),?_⟩
  rintro ⟨s,g,⟨r⟩⟩
  letI := localization k
  have e : (Q).map g ≫ (Q).map ((comparison X).ι.app s) = 𝟙 _ := by
    rw [← Functor.map_comp]
    have h := HomotopyCategory.eq_of_homotopy _ _ r
    have a := DerivedCategory.quotientCompQhIso M
    rw [← cancel_epi (a.hom.app X),← a.hom.naturality]
    change (Qh).map ((q).map _) ≫ a.hom.app X = _
    rw [h]
    exact ((q ⋙ Qh).map_id X |> fun a' => congrArg (· ≫ a.hom.app X) a').trans
      ((id_comp _).trans (comp_id _).symm)
  exact (PerfectNerve.derived X).mpr (fieldPerfect_of_retract _ _ e
    ((PerfectNerve.derived _).mp ((stage_data X).2.1 s)))

theorem perfect_iff_preserves :
    PerfectNerve.Good X ↔
      ∀ Y : CochainComplex (ModuleCat.{u} k) ℤ,
        PreservesColimit (stages Y ⋙ q) (fromObject X) := by
  constructor
  · intro h Y
    exact preservesColimit_of_preserves_colimit_cocone (quotientColimit Y)
      (hom_colimit Y h).some
  intro h
  letI := h X
  obtain ⟨s,g,r⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (fromObject X) (quotientColimit X)) (𝟙 ((q).obj X))
  obtain ⟨g,rfl⟩ := (q).map_surjective (show (q).obj X ⟶ (q).obj ((stages X).obj s) from g)
  apply (perfect_iff_retract X).mpr
  refine ⟨s,g,⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  erw [Functor.map_comp,(q).map_id X]
  exact r

end GLCFoundations.FieldStages
