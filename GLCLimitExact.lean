import GLCLimitSupport
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}

open Pretriangulated

theorem relation (i : ℕ) :
    (Q).map (f i) ≫ (Q).map (legMap f (i+1)) = (Q).map (legMap f i) := by
  have w : (Q).map (diff f) ≫ (Q).map (mappingCone.inr (diff f)) = 0 :=
    comp_distTriang_mor_zero₁₂ _ (HomotopyCategory.mappingCone_triangleh_distinguished (diff f))
  have e := congrArg (fun g => (Q).map (inc F i) ≫ g) w
  dsimp only at e
  rw [comp_zero,← assoc,← Functor.map_comp,on_diff,Functor.map_sub,
    Preadditive.sub_comp,sub_eq_zero,Functor.map_comp,assoc] at e
  unfold legMap
  rw [Functor.map_comp,Functor.map_comp]
  exact e.symm

theorem commute {i j : ℕ} (h : i ≤ j) :
    (Q).map (link f h) ≫ (Q).map (legMap f j) = (Q).map (legMap f i) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [show link f (le_refl i) = 𝟙 _ from Functor.OfSequence.map_id f i,(Q).map_id,id_comp]
  | succ j h ih =>
    rw [show link f (Nat.le.step h) = link f h ≫ f j from
      (Functor.OfSequence.map_comp f i j (j+1) h (Nat.le_succ j)).trans
        (congrArg (fun g => link f h ≫ g) (Functor.OfSequence.map_le_succ f j)),
      Functor.map_comp,assoc,relation,ih]

variable (a : CoproductFiniteSupport (ULift.{u} ℕ) X)
include a

/-- The connecting morphism out of the telescope vanishes on such maps. -/
theorem onto (x : X ⟶ (Q).obj (telescope f)) :
    ∃ y : X ⟶ (Q).obj (sum F), x = y ≫ (Q).map (mappingCone.inr (diff f)) := by
  letI := quotient_sums (k := k) (ULift.{u} ℕ)
  let T := mappingCone.triangleh (diff f)
  have t := HomotopyCategory.mappingCone_triangleh_distinguished (diff f)
  apply Triangle.coyoneda_exact₃ T t x
  apply inject f ((Q) ⋙ CategoryTheory.shiftFunctor K (1 : ℤ)) a
  change (x ≫ T.mor₃) ≫ T.mor₁⟦(1 : ℤ)⟧' = 0
  rw [assoc,comp_distTriang_mor_zero₃₁ T t,comp_zero]

theorem factors (x : X ⟶ (Q).obj (telescope f)) :
    ∃ i, ∃ y : X ⟶ (Q).obj (F i), y ≫ (Q).map (legMap f i) = x := by
  letI := quotient_sums (k := k) (ULift.{u} ℕ)
  obtain ⟨y,rfl⟩ := onto f a x
  obtain ⟨s,g,rfl⟩ := finite (Q) a y
  let N := s.sup ULift.down
  refine ⟨N,∑ j ∈ s.attach, g j.val ≫ (Q).map
    (link f (show j.val.down ≤ N from Finset.le_sup j.property)),?_⟩
  rw [Preadditive.sum_comp,Preadditive.sum_comp]
  simp only [assoc,commute]
  exact Finset.sum_attach s (fun j => g j ≫ (Q).map (legMap f j.down)) |>.trans (by
    simp only [legMap,Functor.map_comp])

/-- Two lifts of a class coincide at a common later stage. -/
theorem eventually_equal {i j : ℕ} (x : X ⟶ (Q).obj (F i)) (y : X ⟶ (Q).obj (F j)) :
    x ≫ (Q).map (legMap f i) = y ≫ (Q).map (legMap f j) ↔
    ∃ N, ∃ (l : i ≤ N) (r : j ≤ N), x ≫ (Q).map (link f l) = y ≫ (Q).map (link f r) := by
  constructor
  · intro e
    letI := quotient_sums (k := k) (ULift.{u} ℕ)
    let z := x ≫ (Q).map (inc F i) - y ≫ (Q).map (inc F j)
    have h : z ≫ (Q).map (mappingCone.inr (diff f)) = 0 := by
      unfold z
      rw [Preadditive.sub_comp,assoc,assoc,
        ← Functor.map_comp,← Functor.map_comp,sub_eq_zero]
      exact e
    obtain ⟨v,hv⟩ : ∃ v, z = v ≫ (Q).map (diff f) :=
      Triangle.coyoneda_exact₂ _ (HomotopyCategory.mappingCone_triangleh_distinguished (diff f)) z h
    obtain ⟨b,hb⟩ := kill_fold f (Q) a v
    let N := b+i+j+1
    have l : i ≤ N := by unfold N;omega
    have r : j ≤ N := by unfold N;omega
    refine ⟨N,l,r,?_⟩
    have hz : z ≫ (Q).map (foldTo f N) = 0 := by rw [hv,assoc,hb N (by unfold N;omega)]
    unfold z at hz
    rw [Preadditive.sub_comp,assoc,assoc,← Functor.map_comp,← Functor.map_comp,
      fold_on _ l,fold_on _ r,sub_eq_zero] at hz
    exact hz
  rintro ⟨N,l,r,e⟩
  rw [← commute f l,← commute f r,← assoc,← assoc,e]

end GLCFoundations.FieldStages.Weights.Telescope.Compact
