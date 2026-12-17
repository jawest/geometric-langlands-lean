import GLCSimplexStageDescent

/-! # Rational edges that do and do not admit a finite-stage lift -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "M" => Mod k
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Mapping
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}

open ConeTrack

theorem read_push (f : B ⟶ X) (n : ℕ) :
    (FiberCone.push k A f).app (op ⦋n⦌) ≫ simplexRead k A X n =
      simplexRead k A B n ≫ (postcompose (R := k) (F := A) f).f (-(n : ℤ)) := by
  let D := linearHomComplex k A B
  let L := linearHomComplex k A X
  let p := postcompose (R := k) (F := A) f
  rw [FiberCone.push_eq]
  change (Abelian.DoldKan.Γ.map (tr.map p)).app _ ≫ top (tr.obj L) n ≫ read L n =
    (top (tr.obj D) n ≫ read D n) ≫ p.f _
  rw [← assoc,top_map,assoc,read_map,assoc]

namespace Rational
open FieldStages.Rational CochainComplex
open SignedSpan.Rational (line)

theorem finite_line : BoundedFiniteFieldGrading line.X := by
  have off (i : ℤ) (h : i ≠ 0) : IsZero (line.X i) :=
    isZero_single_obj_X _ 0 (ModuleCat.of ℚ ℚ) i h
  refine ⟨fun i => ?_,0,0,fun i h => off i (by omega)⟩
  by_cases e : i = 0
  · subst i
    exact FiniteDimensional.of_injective
      (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).toLinearEquiv.toLinearMap
      (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).toLinearEquiv.injective
  letI := PerfectNerve.small (off i e)
  infer_instance

def unitCoordinate : Cochain line (model U) (-1) :=
  Cochain.mk fun i j _ =>
    if h : i = 0 then (singleObjXIsoOfEq _ 0 (ModuleCat.of ℚ ℚ) i h).hom ≫
      (zeroDifferentialHomologyIso (fun _ => ModuleCat.of ℚ ℚ) j).inv
    else 0

abbrev unitEdge := cochainEdge ℚ line (model U) unitCoordinate

theorem positive :
    (∃ s, ∃ y : (mappingModule ℚ line ((stages U).obj s)) _⦋1⦌,
      ((FiberCone.push ℚ line (inc U s)).app (op ⦋1⦌)).hom y = unitEdge) ∧
    ¬ ∃ z, ((mappingModule ℚ line (model U)).σ 0).hom z = unitEdge := by
  refine ⟨simplex_factor U finite_line 1 unitEdge,?_⟩
  rintro ⟨z,h⟩
  have r := simplexRead_degenerate ℚ line (model U) 0 z
  rw [h,unitEdge,simplexRead_cochainEdge] at r
  have t := Cochain.congr_v r 0 (-1) (by omega)
  simp only [unitCoordinate,Cochain.mk_v,dite_true,Cochain.zero_v] at t
  let a := singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ) 0 rfl
  let b := zeroDifferentialHomologyIso (fun _ => ModuleCat.of ℚ ℚ) (-1)
  have v : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
    calc
      _ = a.inv ≫ (a.hom ≫ b.inv) ≫ b.hom := by simp
      _ = 0 := by rw [show a.hom ≫ b.inv = 0 from t]; simp
  exact one_ne_zero (α := ℚ) (congrArg (fun f => ModuleCat.Hom.hom f (1 : ℚ)) v)

def allCoordinates : Cochain U (model U) (-1) :=
  Cochain.mk fun _ j _ => (fieldCohomologyModelProjection U).f j

theorem no_support (s : Finset (vectors U)) (z : Cochain U ((stages U).obj s) (-1)) :
    z.comp (Cochain.ofHom (inc U s)) (add_zero _) ≠ allCoordinates := by
  intro h
  let g : U ⟶ (stages U).obj s := {
    f := fun j => z.v (j+1) j (by omega)
    comm' := fun i j _ => by
      rw [stages_flat]
      change _ ≫ 0 = 0 ≫ _
      rw [comp_zero,zero_comp] }
  have r : g ≫ inc U s = fieldCohomologyModelProjection U := by
    apply HomologicalComplex.Hom.ext
    funext j
    have t := Cochain.congr_v h (j+1) j (by omega)
    rw [Cochain.comp_zero_cochain_v,Cochain.ofHom_v,allCoordinates,Cochain.mk_v] at t
    exact t
  apply unbounded_union.2.2
  refine ⟨s,g,?_⟩
  change Nonempty (Homotopy (g ≫ inc U s ≫ fieldCohomologyModelMap U) (𝟙 U))
  rw [← assoc,r]
  exact ⟨(fieldCohomologyModelHomotopy U).symm⟩

abbrev large := (mappingCone.snd (𝟙 U)).comp allCoordinates (zero_add _)

/-- Even the contractible cone of the identity of U can see all the
coordinates at once in an actual 1-simplex. -/
theorem strict_failure :
    PerfectNerve.Good T ∧
    ¬ ∃ s, ∃ y : (mappingModule ℚ T ((stages U).obj s)) _⦋1⦌,
      ((FiberCone.push ℚ T (inc U s)).app (op ⦋1⦌)).hom y = cochainEdge ℚ T (model U) large := by
  refine ⟨FieldStages.Rational.strict_failure.1,?_⟩
  rintro ⟨s,y,h⟩
  let z : Cochain T ((stages U).obj s) (-1) :=
    (simplexRead ℚ T ((stages U).obj s) 1).hom y
  have r : z.comp (Cochain.ofHom (inc U s)) (add_zero _) = large := by
    have t := congrArg (fun m => ModuleCat.Hom.hom m y) (read_push (model U) (A := T) (inc U s) 1)
    refine t.symm.trans ?_
    change (simplexRead ℚ T (model U) 1).hom
      (((FiberCone.push ℚ T (inc U s)).app (op ⦋1⦌)).hom y) = _
    rw [h,simplexRead_cochainEdge]
  apply no_support s ((Cochain.ofHom (mappingCone.inr (𝟙 U))).comp z (zero_add _))
  rw [Cochain.comp_assoc_of_first_is_zero_cochain,r,large,mappingCone.inr_snd_assoc]

end Rational
end Mapping
end GLCFoundations.FieldStages
