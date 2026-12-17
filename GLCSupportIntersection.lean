import GLCSupportImage
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

abbrev mask (s : Finset J) : ∐ F ⟶ ∐ F := cut F s ≫ inc F s

theorem inj_mask (j : J) (s : Finset J) :
    Sigma.ι F j ≫ mask F s = if j ∈ s then Sigma.ι F j else 0 := by
  have h : Sigma.ι F j ≫ cut F s = if hj : j ∈ s then leg F s ⟨j,hj⟩ else 0 :=
    Cofan.IsColimit.fac (coproductIsCoproduct F)
      (fun j => if hj : j ∈ s then leg F s ⟨j,hj⟩ else 0) j
  rw [mask,← assoc,h]
  by_cases e : j ∈ s
  · rw [dif_pos e,if_pos e]
    exact include_leg (sumFan F) s ⟨j,e⟩
  rw [dif_neg e,if_neg e,zero_comp]

theorem masks (s t : Finset J) : mask F s ≫ mask F t = mask F (s ⊓ t) := by
  apply Sigma.hom_ext
  intro j
  rw [← assoc,inj_mask,inj_mask]
  by_cases h : j ∈ s
  · rw [if_pos h,inj_mask]
    simp [h]
  rw [if_neg h,zero_comp]
  simp [h]

variable (A : Ch k)
abbrev atStage (s : Finset J) := (functor A).obj ((diagram F).obj s)
abbrev up {s t : Finset J} (e : s ≤ t) : atStage F A s ⟶ atStage F A t :=
  (functor A).map ((diagram F).map (homOfLE e))

theorem up_put {s t : Finset J} (e : s ≤ t) :
    up F A e ≫ put F A t = put F A s :=
  ((functor A).mapCocone (coc F)).w (homOfLE e)

theorem fixes {i : SimplexCategoryᵒᵖ} {s : Finset J} (x : (atStage F A s).obj i) :
    ((functor A).map (mask F s)).app i ((put F A s).app i x) = (put F A s).app i x := by
  change (put F A s ≫ (functor A).map (mask F s)).app i x = _
  rw [put,← Functor.map_comp,mask,← assoc,inc_cut,id_comp]

/-- If two simplices coincide in the coproduct, both descend to their
intersection. In particular no new identifications arise at a latching map. -/
theorem intersection {i : SimplexCategoryᵒᵖ} {s t : Finset J}
    (x : (atStage F A s).obj i) (y : (atStage F A t).obj i)
    (h : (put F A s).app i x = (put F A t).app i y) :
    ∃ w : (atStage F A (s ⊓ t)).obj i,
      (up F A inf_le_left).app i w = x ∧ (up F A inf_le_right).app i w = y := by
  let z := (put F A s).app i x
  let w := (takeAt F A (s ⊓ t)).app i z
  have u : (put F A (s ⊓ t)).app i w = z := by
    change ((functor A).map (cut F (s ⊓ t)) ≫ (functor A).map (inc F (s ⊓ t))).app i z = _
    rw [← Functor.map_comp,← show mask F s ≫ mask F t = cut F (s ⊓ t) ≫ inc F (s ⊓ t)
      from masks F s t,Functor.map_comp]
    change ((functor A).map (mask F t)).app i (((functor A).map (mask F s)).app i
      ((put F A s).app i x)) = (put F A s).app i x
    rw [fixes,h,fixes]
  refine ⟨w,?_,?_⟩
  · have e := congrArg ((takeAt F A s).app i) u
    change (put F A (s ⊓ t) ≫ takeAt F A s).app i w = (put F A s ≫ takeAt F A s).app i x at e
    rw [agreeAt F inf_le_left,put_take] at e
    exact e
  have e := congrArg ((takeAt F A t).app i) (u.trans h)
  change (put F A (s ⊓ t) ≫ takeAt F A t).app i w = (put F A t ≫ takeAt F A t).app i y at e
  rw [agreeAt F inf_le_right,put_take] at e
  exact e

end GLCFoundations.FieldStages.Weights.FiniteSupport
