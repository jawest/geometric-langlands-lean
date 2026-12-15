import GLCAlexanderWhitney
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.DoldKan.Normalized
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.Decomposition
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Alexander–Whitney component maps on normalized simplicial modules

Use the pointwise tensor product of simplicial modules. Restrict the first
factor to the front interval and the second to the back interval, then
project each factor to the normalized Moore complex. This kills every
common degeneracy, so the map factors through the normalized source.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.AlexanderWhitney

variable {p q n : ℕ}

/-- A common degeneracy repeats two adjacent vertices. At least one of
the two intervals contains both, even if one interval is a vertex. -/
theorem cut_nonmono (h : p + q = n + 1) (i : Fin (n + 1)) :
    ¬ Mono (front h ≫ SimplexCategory.σ i) ∨ ¬ Mono (back h ≫ SimplexCategory.σ i) := by
  have aux {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n + 1⦌) (a b : Fin (m + 1))
      (ha : f.toOrderHom a = i.castSucc) (hb : f.toOrderHom b = i.succ) :
      ¬ Mono (f ≫ SimplexCategory.σ i) := by
    rw [SimplexCategory.mono_iff_injective]
    intro hinj
    have he : a = b := hinj (by
      change i.predAbove (f.toOrderHom a) = i.predAbove (f.toOrderHom b)
      rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self])
    rw [he, hb] at ha
    exact (Fin.ne_of_gt (Fin.castSucc_lt_succ i)) ha
  by_cases hi : i.val < p
  · left
    apply aux (front h) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ <;> rfl
  · right
    apply aux (back h) ⟨i.val - p, by omega⟩ ⟨i.val - p + 1, by omega⟩
    · apply Fin.ext
      change i.val - p + p = i.val
      omega
    · apply Fin.ext
      change i.val - p + 1 + p = i.val + 1
      omega

variable {R : Type u} [CommRing R]
  (X Y : SimplicialObject (ModuleCat.{u} R))
  {X' Y' : SimplicialObject (ModuleCat.{u} R)}

/-- The pointwise tensor product of two simplicial modules. -/
abbrev pointwise : SimplicialObject (ModuleCat.{u} R) :=
  Monoidal.FunctorCategory.tensorObj X Y

/-- Apply a simplicial map in each factor. -/
abbrev pointwiseMap (f : X ⟶ X') (g : Y ⟶ Y') : pointwise X Y ⟶ pointwise X' Y' :=
  Monoidal.FunctorCategory.tensorHom f g

/-- Normalized Moore chains. -/
abbrev chains := (normalizedMooreComplex _).obj X

/-- The Dold–Kan projection on simplices. -/
def project (n : ℕ) : X _⦋n⦌ ⟶ (chains X).X n :=
  (PInftyToNormalizedMooreComplex X).f n

/-- Inclusion of the normalized submodule. -/
def includeN (n : ℕ) : (chains X).X n ⟶ X _⦋n⦌ :=
  (inclusionOfMooreComplexMap X).f n

theorem project_includeN (n : ℕ) : project X n ≫ includeN X n = PInfty.f n :=
  HomologicalComplex.congr_hom
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X) n

theorem includeN_project (n : ℕ) : includeN X n ≫ project X n = 𝟙 _ :=
  HomologicalComplex.congr_hom (splitMonoInclusionOfMooreComplexMap X).id n

theorem project_naturality (f : X ⟶ X') (n : ℕ) :
    f.app (op ⦋n⦌) ≫ project X' n =
      project X n ≫ ((normalizedMooreComplex _).map f).f n :=
  HomologicalComplex.congr_hom (PInftyToNormalizedMooreComplex_naturality f) n

theorem project_degenerate {m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (hθ : ¬ Mono θ) :
    X.map θ.op ≫ project X n = 0 := by
  haveI : Mono (includeN X n) := by
    rw [includeN, inclusionOfMooreComplexMap_f]
    infer_instance
  rw [← cancel_mono (includeN X n), Category.assoc, project_includeN,
    degeneracy_comp_PInfty X n θ hθ, zero_comp]

/-- Cut the two factors of a simplex, then normalize each separately. -/
def projectedCut (h : p + q = n) :
    (pointwise X Y) _⦋n⦌ ⟶ tensorObj ((chains X).X p) ((chains Y).X q) :=
  (X.map (front h).op ≫ project X p) ⊗ (Y.map (back h).op ≫ project Y q)

theorem projectedCut_naturality (f : X ⟶ X') (g : Y ⟶ Y') (h : p + q = n) :
    (pointwiseMap X Y f g).app (op ⦋n⦌) ≫ projectedCut X' Y' h = projectedCut X Y h ≫
      (((normalizedMooreComplex _).map f).f p ⊗ ((normalizedMooreComplex _).map g).f q) := by
  change (f.app (op ⦋n⦌) ⊗ g.app (op ⦋n⦌)) ≫ _ = _
  rw [projectedCut, projectedCut, ← tensor_comp, ← tensor_comp, ← Category.assoc,
    ← Category.assoc, ← f.naturality, ← g.naturality]
  simp only [Category.assoc, project_naturality]

theorem projectedCut_degenerate (h : p + q = n + 1) (i : Fin (n + 1)) :
    (pointwise X Y).σ i ≫ projectedCut X Y h = 0 := by
  change (X.map (SimplexCategory.σ i).op ⊗ Y.map (SimplexCategory.σ i).op) ≫ _ = _
  rw [projectedCut, ← tensor_comp, ← Category.assoc, ← Category.assoc,
    ← X.map_comp, ← Y.map_comp, ← op_comp, ← op_comp]
  rcases cut_nonmono h i with hx | hy
  · rw [project_degenerate X _ hx, MonoidalPreadditive.zero_tensor]
  · rw [project_degenerate Y _ hy, MonoidalPreadditive.tensor_zero]

/-- Component in bidegree (p,q) on the normalized source. -/
def normalizedCut (h : p + q = n) :
    (chains (pointwise X Y)).X n ⟶ tensorObj ((chains X).X p) ((chains Y).X q) :=
  includeN (pointwise X Y) n ≫ projectedCut X Y h

/-- The component acts on the projected input by cutting any representative. -/
theorem factorization (h : p + q = n) :
    project (pointwise X Y) n ≫ normalizedCut X Y h = projectedCut X Y h := by
  rw [normalizedCut, ← Category.assoc, project_includeN]
  cases n with
  | zero =>
    rw [PInfty_f_0]
    exact Category.id_comp _
  | succ n =>
    have hz : (Q (X := pointwise X Y) (n + 1)).f (n + 1) ≫ projectedCut X Y h = 0 := by
      rw [decomposition_Q, Preadditive.sum_comp]
      apply Finset.sum_eq_zero
      intro i _
      rw [Category.assoc, Category.assoc, projectedCut_degenerate, comp_zero, comp_zero]
    have he := congrArg (fun z => z ≫ projectedCut X Y h)
      (P_add_Q_f (X := pointwise X Y) (n + 1) (n + 1))
    dsimp only at he
    rw [Preadditive.add_comp, hz, add_zero, Category.id_comp] at he
    exact he

theorem normalizedCut_naturality (f : X ⟶ X') (g : Y ⟶ Y') (h : p + q = n) :
    ((normalizedMooreComplex _).map (pointwiseMap X Y f g)).f n ≫ normalizedCut X' Y' h =
      normalizedCut X Y h ≫
        (((normalizedMooreComplex _).map f).f p ⊗ ((normalizedMooreComplex _).map g).f q) := by
  have he : ((normalizedMooreComplex _).map (pointwiseMap X Y f g)).f n ≫
      includeN (pointwise X' Y') n =
      includeN (pointwise X Y) n ≫ (pointwiseMap X Y f g).app (op ⦋n⦌) :=
    HomologicalComplex.congr_hom
      ((inclusionOfMooreComplex _).naturality (pointwiseMap X Y f g)) n
  rw [normalizedCut, normalizedCut, ← Category.assoc, he, Category.assoc,
    projectedCut_naturality, Category.assoc]

open scoped TensorProduct in
/-- The normalized input formed by projecting a pair of simplices. -/
def normalizedPair {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (chains (pointwise X Y)).X n :=
  (project (pointwise X Y) n).hom (x ⊗ₜ[R] y)

open scoped TensorProduct in
theorem normalizedCut_pair (h : p + q = n) (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (normalizedCut X Y h).hom (normalizedPair X Y x y) =
      (project X p).hom ((X.map (front h).op).hom x) ⊗ₜ[R]
        (project Y q).hom ((Y.map (back h).op).hom y) :=
  congrArg (fun f => ModuleCat.Hom.hom f (x ⊗ₜ[R] y)) (factorization X Y h)

open scoped TensorProduct in
/-- In degree two the mixed degeneracies give a preimage of every pure
tensor of normalized edges. -/
theorem normalizedCut_mixed (x : (chains X).X 1) (y : (chains Y).X 1) :
    (normalizedCut X Y (show 1 + 1 = 2 from rfl)).hom
      (normalizedPair X Y ((X.σ 1).hom ((includeN X 1).hom x))
        ((Y.σ 0).hom ((includeN Y 1).hom y))) = x ⊗ₜ[R] y := by
  rw [normalizedCut_pair, triangle_cut.1, triangle_cut.2]
  have h₁ : X.σ (1 : Fin 2) ≫ X.map (SimplexCategory.δ 2).op = 𝟙 _ :=
    X.δ_comp_σ_succ (i := (1 : Fin 2))
  have h₂ : Y.σ (0 : Fin 2) ≫ Y.map (SimplexCategory.δ 0).op = 𝟙 _ :=
    Y.δ_comp_σ_self (i := (0 : Fin 2))
  have hx : includeN X 1 ≫ (X.σ 1 ≫ X.map (SimplexCategory.δ 2).op) ≫ project X 1 = 𝟙 _ := by
    rw [h₁, Category.id_comp, includeN_project]
  have hy : includeN Y 1 ≫ (Y.σ 0 ≫ Y.map (SimplexCategory.δ 0).op) ≫ project Y 1 = 𝟙 _ := by
    rw [h₂, Category.id_comp, includeN_project]
  exact congrArg₂ (fun a b => a ⊗ₜ[R] b)
    (congrArg (fun f => ModuleCat.Hom.hom f x) hx)
    (congrArg (fun f => ModuleCat.Hom.hom f y) hy)

end GLCFoundations.AlexanderWhitney
