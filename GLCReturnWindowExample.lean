import GLCReturnWindowMove
import GLCReturnWindowSplit
import GLCIdemRational
import GLCSupportTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.ReturnWindow
open scoped Classical
open Ladder (ArrowCode tag)
open Ladder.Window (nodes src dst)
open CoherentNerve CoherentNerve.Cocones FilteredField
open CommaFinal (act)
open Cylinder (Witness)
variable {J : Type u} [SmallCategory J] {o : J} {S T : SSet.{u+1}}

open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] [IsFiltered J] {d : shape J ⟶ ambient k}

namespace Branch
open Mode
open Telescope.Idem.Rational (cube V H)
open FiniteSupport.Rational (copies)
variable (D : Finset (Set ℕ) ⥤ Ch ℚ) (B : Ch ℚ)

theorem same (x : Index) (e : x.2 = bare) :
    (system D B).obj x = D.obj x.1 := by
  change value D B x.1 x.2 = _
  rw [e];rfl

theorem same_map {x y : Index} (a : x.2 = bare) (b : y.2 = bare) (f : x ⟶ y) :
    (system D B).map f = eqToHom (same D B x a) ≫ D.map f.1 ≫
      eqToHom (same D B y b).symm := by
  obtain ⟨s,x⟩ := x
  obtain ⟨t,y⟩ := y
  change x = bare at a
  change y = bare at b
  subst x;subst y
  change D.map f.1 = 𝟙 _ ≫ D.map f.1 ≫ 𝟙 _
  rw [id_comp,comp_id]

abbrev growth := system (FieldStages.diagram copies) cube

theorem visible : SplitOn labels copies (nerveDiagram growth) (fun x => x.2 = bare) where
  above i := ⟨(i.1,bare),⟨(𝟙 _,drop _ _)⟩,rfl⟩
  cover s := ⟨(s,bare),le_refl _⟩
  flags n x h := by
    apply congrArg (@CoherentNerve.strict (Ch ℚ) _ _ n)
    refine CategoryTheory.Functor.ext (fun i => same _ _ _ (h i)) ?_
    intro i j f
    exact same_map _ _ (h i) (h j) (x.down.map f)

def erase (s : Finset (Set ℕ)) : ((s,extra) : Index) ⟶ (s,extra) :=
  (𝟙 _,drop _ _)

theorem noniso (s : Finset (Set ℕ)) : ¬ QuasiIso ((system D cube).map (erase s)) := by
  let a : cube ⟶ (system D cube).obj (s,extra) := biprod.inr
  let b : (system D cube).obj (s,extra) ⟶ cube := biprod.snd
  have ab : a ≫ b = 𝟙 _ := biprod.inr_snd
  have killed : a ≫ (system D cube).map (erase s) = 0 := by
    change biprod.inr ≫ biprod.map (D.map (𝟙 s)) (0 : cube ⟶ cube) = 0
    rw [biprod.inr_map,zero_comp]
  intro h
  haveI := (quasiIsoAt_iff_isIso_homologyMap _ 0).mp ((quasiIso_iff _).mp h 0)
  have t : homologyMap a 0 = 0 := by
    apply (cancel_mono (homologyMap ((system D cube).map (erase s)) 0)).mp
    rw [← homologyMap_comp,killed,homologyMap_zero,zero_comp]
  have w : 𝟙 (V 3) = 0 := by
    have l := congrArg (fun f => homologyMap f 0) ab
    dsimp only at l
    rw [homologyMap_comp,t,zero_comp,homologyMap_id] at l
    rw [← (H 3).inv_hom_id,← comp_id (H 3).inv,← l,comp_zero,zero_comp]
  exact one_ne_zero (α:=ℚ) (congrArg (fun f : V 3 ⟶ V 3 =>
    f.hom (fun _ => (1 : ℚ)) 0) w)

end Branch

end GLCFoundations.ReturnWindow
