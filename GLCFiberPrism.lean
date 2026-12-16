import GLCFiberPost

/-! # The first prism simplex detects the signed fiber coordinate

The interval is in the second map in composition, so the surviving
Alexander–Whitney cut has lengths 1 and n and prism index zero.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open HomologicalComplex CochainComplex CochainComplex.HomComplex AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.FiberCone
open SimplicialModule AlexanderWhitney PathExtension ConeTrack TruncatedHom EndpointPath
open PathPrism

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (K : CochainComplex A ℤ)
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

private theorem head_zero {n p q : ℕ} (h : p + q = n+1) (i : Fin (n+1))
    (hm : ¬ Mono (front h ≫ (step.{u} i).down)) :
    (simplexRead k (obj f) G p).hom
      (((mappingModule k (obj f) G).map (front h).op).hom
        (((mappingModule k (obj f) G).map (step.{u} i).down.op).hom (fiberPath f k))) = 0 := by
  let X := mappingModule k (obj f) G
  change (X.map (step.{u} i).down.op ≫ X.map (front h).op ≫
    simplexRead k (obj f) G p).hom (fiberPath f k) = _
  dsimp only [X]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp, simplexRead,
    ← Category.assoc, project_degenerate (mappingModule k (obj f) G) _ hm, zero_comp, ModuleCat.hom_zero,
    LinearMap.zero_apply]

private theorem head_long {n p q : ℕ} (h : (p+1+1) + q = n+1) (i : Fin (n+1)) :
    (simplexRead k (obj f) G (p+1+1)).hom
      (((mappingModule k (obj f) G).map (front h).op).hom
        (((mappingModule k (obj f) G).map (step.{u} i).down.op).hom (fiberPath f k))) = 0 := by
  apply head_zero
  rw [SimplexCategory.mono_iff_injective]
  intro he
  have e := Fintype.card_le_of_injective _ he
  change Fintype.card (Fin (p+1+1+1)) ≤ Fintype.card (Fin 2) at e
  simp at e

private theorem short_cut {n : ℕ} (x : (mappingModule k K (obj f)) _⦋n⦌)
    (i : Fin (n+1)) :
    (simplexRead k K G (n+1)).hom ((whisker k K f).app _
      (((mappingModule k K (obj f)).σ i).hom x, step i)) =
    Cochain.comp ((simplexRead k K (obj f) n).hom
      (((mappingModule k K (obj f)).map (back (show 1+n=n+1 by omega)).op).hom
        (((mappingModule k K (obj f)).σ i).hom x)))
      ((simplexRead k (obj f) G 1).hom
        (((mappingModule k (obj f) G).map (front (show 1+n=n+1 by omega)).op).hom
          (((mappingModule k (obj f) G).map (step.{u} i).down.op).hom (fiberPath f k)))) (by omega) := by
  let X := mappingModule k K (obj f)
  let Y := mappingModule k (obj f) G
  change (simplexRead k K G (n+1)).hom (composeSimplex k K (obj f) G
    ((Y.map (step.{u} i).down.op).hom (fiberPath f k)) ((X.σ i).hom x)) = _
  have e : back (zero_add (n+1)) = 𝟙 _ := by
    ext l
    simp [back, SimplexCategory.subinterval]
  rw [composeSimplex_read, sumCuts_left, e, op_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, LinearMap.id_apply, simplexRead_degenerate, Cochain.zero_comp, zero_add]
  dsimp only [X,Y]
  cases n with
  | zero => rw [sumCuts_zero]
  | succ n =>
    rw [sumCuts_left, sumCuts, Finset.sum_eq_zero, add_zero]
    intro j _
    rw [head_long k f (p := j.val), Cochain.comp_zero]

theorem prism_late {n : ℕ} (x : (mappingModule k K (obj f)) _⦋n⦌)
    (i : Fin (n+1)) (hi : i ≠ 0) :
    (simplexRead k K G (n+1)).hom ((whisker k K f).app _
      (((mappingModule k K (obj f)).σ i).hom x, step i)) = 0 := by
  rw [short_cut, head_zero, Cochain.comp_zero]
  rw [SimplexCategory.mono_iff_injective]
  intro h
  apply (show (0 : Fin 2) ≠ 1 by decide)
  apply h
  have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
  change (if 0 < i.val+1 then (0 : Fin 2) else 1) =
    (if 1 < i.val+1 then 0 else 1)
  rw [if_pos (by omega), if_pos (by omega)]

theorem prism_first {n : ℕ} (x : (mappingModule k K (obj f)) _⦋n⦌) :
    (simplexRead k K G (n+1)).hom ((whisker k K f).app _
      (((mappingModule k K (obj f)).σ 0).hom x, step 0)) =
    ((simplexRead k K (obj f) n).hom x).comp (trace f)
      (show -(n : ℤ) + -1 = -((n+1 : ℕ) : ℤ) by omega) := by
  have he : front (show 1+n=n+1 by omega) ≫ (step.{u} (0 : Fin (n+1))).down = 𝟙 _ := by
    ext j : 3
    fin_cases j <;> rfl
  have hf : back (show 1+n=n+1 by omega) = SimplexCategory.δ 0 := by
    ext j : 3
    rfl
  rw [short_cut, ← LinearMap.comp_apply (((mappingModule k (obj f) G).map
    (front (show 1+n=n+1 by omega)).op).hom), ← ModuleCat.hom_comp,
    ← CategoryTheory.Functor.map_comp, ← op_comp, he, op_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, LinearMap.id_apply, fiberPath_read, hf]
  have hx : (((mappingModule k K (obj f)).δ 0).hom
      (((mappingModule k K (obj f)).σ (0 : Fin (n+1))).hom x)) = x :=
    congrArg (fun m => ModuleCat.Hom.hom m x)
      ((mappingModule k K (obj f)).δ_comp_σ_self (i := (0 : Fin (n+1))))
  erw [hx]

theorem whisker_prism {n : ℕ} (x : (mappingModule k K (obj f)) _⦋n⦌) :
    ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
      (simplexRead k K G (n+1)).hom ((whisker k K f).app _
        (((mappingModule k K (obj f)).σ i).hom x, step i)) =
    ((simplexRead k K (obj f) n).hom x).comp (trace f)
      (show -(n : ℤ) + -1 = -((n+1 : ℕ) : ℤ) by omega) := by
  rw [Finset.sum_eq_single 0, prism_first, Fin.val_zero, pow_zero, one_smul]
  · intro i _ hi
    rw [prism_late k K f x i hi, smul_zero]
  · simp

end GLCFoundations.FiberCone
