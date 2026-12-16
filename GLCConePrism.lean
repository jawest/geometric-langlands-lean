import GLCConeCoconeMap

/-!
# The signed prism of the coherent cone path

On the prism over an n-simplex, Alexander–Whitney composition sees only
the last prism simplex and its cut of lengths n and 1. The resulting sign
is exactly the shift sign of the connective cone witness.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open HomologicalComplex CochainComplex CochainComplex.HomComplex AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConeTrack
open SimplicialModule AlexanderWhitney PathExtension MappingFiber TruncatedHom EndpointPath
open PathPrism

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ)
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

private theorem tail_zero {n p q : ℕ} (h : p + q = n+1) (i : Fin (n+1))
    (hm : ¬ Mono (back h ≫ (step.{u} i).down)) :
    (simplexRead k F (mappingCone f) q).hom
      (((mappingModule k F (mappingCone f)).map (back h).op).hom
        (((mappingModule k F (mappingCone f)).map (step.{u} i).down.op).hom (conePath k f))) = 0 := by
  let X := mappingModule k F (mappingCone f)
  change (X.map (step.{u} i).down.op ≫ X.map (back h).op ≫
    simplexRead k F (mappingCone f) q).hom (conePath k f) = _
  dsimp only [X]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp, simplexRead,
    ← Category.assoc, project_degenerate (mappingModule k F (mappingCone f)) _ hm, zero_comp, ModuleCat.hom_zero,
    LinearMap.zero_apply]

private theorem tail_long {n p q : ℕ} (h : p + (q+1+1) = n+1) (i : Fin (n+1)) :
    (simplexRead k F (mappingCone f) (q+1+1)).hom
      (((mappingModule k F (mappingCone f)).map (back h).op).hom
        (((mappingModule k F (mappingCone f)).map (step.{u} i).down.op).hom (conePath k f))) = 0 := by
  apply tail_zero
  rw [SimplexCategory.mono_iff_injective]
  intro he
  have e := Fintype.card_le_of_injective _ he
  change Fintype.card (Fin (q+1+1+1)) ≤ Fintype.card (Fin 2) at e
  simp at e

private theorem short_cut {n : ℕ} (x : (mappingModule k (mappingCone f) T) _⦋n⦌)
    (i : Fin (n+1)) :
    (simplexRead k F T (n+1)).hom ((whisker k T f).app _
      (((mappingModule k (mappingCone f) T).σ i).hom x, step i)) =
    Cochain.comp ((simplexRead k F (mappingCone f) 1).hom
      (((mappingModule k F (mappingCone f)).map (back (show n+1=n+1 from rfl)).op).hom
        (((mappingModule k F (mappingCone f)).map (step.{u} i).down.op).hom (conePath k f))))
      ((simplexRead k (mappingCone f) T n).hom
        (((mappingModule k (mappingCone f) T).map (front (show n+1=n+1 from rfl)).op).hom
          (((mappingModule k (mappingCone f) T).σ i).hom x))) (by omega) := by
  let X := mappingModule k (mappingCone f) T
  let Y := mappingModule k F (mappingCone f)
  change (simplexRead k F T (n+1)).hom (composeSimplex k F (mappingCone f) T
    ((X.σ i).hom x) ((Y.map (step.{u} i).down.op).hom (conePath k f))) = _
  have e : front (add_zero (n+1)) = 𝟙 _ := by
    ext l
    simp [front, SimplexCategory.subinterval]
  rw [composeSimplex_read, sumCuts_right, e, op_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, LinearMap.id_apply, simplexRead_degenerate, Cochain.comp_zero, add_zero]
  dsimp only [X,Y]
  cases n with
  | zero => rw [sumCuts_zero]
  | succ n =>
    rw [sumCuts_right, sumCuts, Finset.sum_eq_zero, zero_add]
    intro j _
    rw [tail_long k f (q := n-j.val), Cochain.zero_comp]

theorem prism_early {n : ℕ} (x : (mappingModule k (mappingCone f) T) _⦋n⦌)
    (i : Fin (n+1)) (hi : i ≠ Fin.last n) :
    (simplexRead k F T (n+1)).hom ((whisker k T f).app _
      (((mappingModule k (mappingCone f) T).σ i).hom x, step i)) = 0 := by
  rw [short_cut, tail_zero, Cochain.zero_comp]
  rw [SimplexCategory.mono_iff_injective]
  intro h
  apply (show (0 : Fin 2) ≠ 1 by decide)
  apply h
  have hi' : i.val ≠ n := fun he => hi (Fin.ext he)
  change (if 0+n < i.val+1 then (0 : Fin 2) else 1) =
    (if 1+n < i.val+1 then 0 else 1)
  rw [if_neg (by omega), if_neg (by omega)]

theorem prism_last {n : ℕ} (x : (mappingModule k (mappingCone f) T) _⦋n⦌) :
    (simplexRead k F T (n+1)).hom ((whisker k T f).app _
      (((mappingModule k (mappingCone f) T).σ (Fin.last n)).hom x, step (Fin.last n))) =
    (mappingCone.inl f).comp ((simplexRead k (mappingCone f) T n).hom x)
      (show -1 + -(n : ℤ) = -((n+1 : ℕ) : ℤ) by omega) := by
  have he : back (show n+1=n+1 from rfl) ≫ (step.{u} (Fin.last n)).down = 𝟙 _ := by
    ext j : 3
    change (if j.val+n < n+1 then (0 : Fin 2) else 1) = j
    fin_cases j <;> simp [Nat.add_comm]
  have hf : front (show n+1=n+1 from rfl) = SimplexCategory.δ (Fin.last n).succ := by
    ext j
    simp [front, SimplexCategory.subinterval, SimplexCategory.δ, Fin.succAbove, Fin.lt_def]
  rw [short_cut, ← LinearMap.comp_apply (((mappingModule k F (mappingCone f)).map (back (show n+1=n+1 from rfl)).op).hom), ← ModuleCat.hom_comp,
    ← CategoryTheory.Functor.map_comp, ← op_comp, he, op_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, LinearMap.id_apply, conePath_read, hf]
  have hx : (((mappingModule k (mappingCone f) T).δ (Fin.last n).succ).hom
      (((mappingModule k (mappingCone f) T).σ (Fin.last n)).hom x)) = x :=
    congrArg (fun m => ModuleCat.Hom.hom m x)
      ((mappingModule k (mappingCone f) T).δ_comp_σ_succ (i := Fin.last n))
  change (mappingCone.inl f).comp ((simplexRead k (mappingCone f) T n).hom
    (((mappingModule k (mappingCone f) T).δ (Fin.last n).succ).hom
      (((mappingModule k (mappingCone f) T).σ (Fin.last n)).hom x))) _ = _
  rw [hx]

/-- Integrate the actual cocone path over a simplex, with the prism orientation. -/
theorem whisker_prism {n : ℕ} (x : (mappingModule k (mappingCone f) T) _⦋n⦌) :
    ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
      (simplexRead k F T (n+1)).hom ((whisker k T f).app _
        (((mappingModule k (mappingCone f) T).σ i).hom x, step i)) =
    (-1 : ℤ)^n • (mappingCone.inl f).comp ((simplexRead k (mappingCone f) T n).hom x)
      (show -1 + -(n : ℤ) = -((n+1 : ℕ) : ℤ) by omega) := by
  rw [Finset.sum_eq_single (Fin.last n), prism_last, Fin.val_last]
  · intro i _ hi
    rw [prism_early k T f x i hi, smul_zero]
  · simp

end GLCFoundations.ConeTrack
