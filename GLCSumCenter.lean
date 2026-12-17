import GLCSumLegs
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)

theorem absorb (p : ℕ) (b : Time n) :
    slide p (Cocones.clock b) ≫ slide p (Cocones.clock (instant n 0)) =
      slide p (Cocones.clock (instant n 0)) := by
  ext i : 3
  change val (slide _ _) (val (slide _ _) i) = val (slide _ _) i
  rcases blocks (p := p) (n := n+1) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [slide,cases_front,slide,cases_front,cases_front]
  rw [slide_back]
  induction i using Fin.lastCases with
  | last => erw [clock_last b,if_neg (by decide)]
  | cast i =>
    rw [clock_old]
    split
    · rw [slide_back,clock_old,if_pos (show val (instant n 0) i = 0 from rfl),slide,cases_front]
    rfl

theorem fixed_center {p : ℕ} {S : SSet.{v}} (d : Δ[p] ⟶ S)
    (y : (under d) _⦋0⦌) (b : Time n) :
    Cocones.move (centerAt d y n) b = centerAt d y n := by
  apply Subtype.ext
  apply read_inj
  let z := (under d).map (down (n+1)).op y
  change Cocones.read (sweep (Cocones.clock b) (sweep (Cocones.clock (instant n 0)) z)) =
    Cocones.read (sweep _ _)
  rw [read_sweep,read_sweep,← FunctorToTypes.map_comp_apply,← op_comp,absorb]

theorem center_tip {S : SSet.{v}} (d : Δ[0] ⟶ S) (y : (under d) _⦋0⦌) :
    (centerAt d y 0).val.tip = Cocones.read (d := d) (n := 0) y := by
  change (sweep (Cocones.clock (instant 0 0)) (ConeData.pull (down 1) y)).tip = _
  rw [← read_tip,read_sweep,read_pull,← FunctorToTypes.map_comp_apply,← op_comp,
    ← FunctorToTypes.map_comp_apply,← op_comp]
  have e : back 0 1 ≫ slide 0 (Cocones.clock (instant 0 0)) ≫ both (𝟙 ⦋0⦌) (down 1) =
      𝟙 ⦋1⦌ := by
    ext i : 3
    change val (both (𝟙 ⦋0⦌) (down 1)) (val (slide 0 (Cocones.clock (instant 0 0))) (val (back 0 1) i)) = i
    rw [slide_back]
    induction i using Fin.lastCases with
    | last => erw [clock_last (instant 0 0),if_neg (by decide),both_back];rfl
    | cast i =>
      erw [clock_old (instant 0 0),if_pos (show val (instant 0 0) i = 0 from rfl),both_front]
      fin_cases i; rfl
  rw [Category.assoc]
  erw [e,op_id,FunctorToTypes.map_id_apply]

end GLCFoundations.FieldStages.Weights.Sums
