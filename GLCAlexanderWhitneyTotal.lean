import GLCAlexanderWhitneyDifferential
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# The Alexander–Whitney chain map to the total tensor complex

The degree n map is a sum of n + 1 maps into the coproduct summands
of Mathlib's tensor complex. The first and second parts of the total
differential reindex this sum in different ways. The boundary terms
outside the first quadrant vanish.
-/

open CategoryTheory Limits Preadditive MonoidalCategory
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.AlexanderWhitney

section Sum

variable {M : Type*} [AddCommMonoid M]

/-- Index the pairs (p,q) with p + q = n once each, in increasing order of p. -/
def sumCuts (n : ℕ) (f : ∀ p q : ℕ, p + q = n → M) : M :=
  ∑ i : Fin (n + 1), f i.val (n - i.val) (by omega)

theorem sumCuts_left (n : ℕ) (f : ∀ p q : ℕ, p + q = n + 1 → M) :
    sumCuts (n + 1) f = f 0 (n + 1) (zero_add _) +
      sumCuts n (fun p q h => f (p + 1) q (left h)) := by
  rw [sumCuts, Fin.sum_univ_succ, sumCuts]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right]

theorem sumCuts_right (n : ℕ) (f : ∀ p q : ℕ, p + q = n + 1 → M) :
    sumCuts (n + 1) f = sumCuts n (fun p q h => f p (q + 1) (right h)) +
      f (n + 1) 0 (add_zero _) := by
  rw [sumCuts, Fin.sum_univ_castSucc, sumCuts]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only [Fin.coe_castSucc]
    congr 1
    omega
  · simp only [Fin.val_last, Nat.sub_self]

end Sum

variable {R : Type u} [CommRing R] {p q n : ℕ}

-- The pin supplies additivity of tensoring by a fixed object. Use it
-- on the curried bifunctor expected by HomologicalComplex.tensorObj.
local instance : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g

local instance (A : ModuleCat.{u} R) :
    ((curriedTensor (ModuleCat R)).obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

/-- Mathlib's tensor complex, the total complex for the curried tensor. -/
abbrev totalTensor (K L : ChainComplex (ModuleCat.{u} R) ℕ) :=
  HomologicalComplex.tensorObj K L

section Tensor

variable (K L : ChainComplex (ModuleCat.{u} R) ℕ)

local notation "T" => curriedTensor (ModuleCat R)
local notation "downN" => ComplexShape.down ℕ

/-- Include a single bidegree into Mathlib's total tensor product. -/
abbrev summand (h : p + q = n) :
    tensorObj (K.X p) (L.X q) ⟶ (HomologicalComplex.tensorObj K L).X n :=
  HomologicalComplex.ιTensorObj K L p q n h

/-- Projection out of the coproduct, identity on (p,q) and zero elsewhere. -/
def coordinate (_h : p + q = n) :
    (HomologicalComplex.tensorObj K L).X n ⟶ tensorObj (K.X p) (L.X q) :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := L) (F := T) (c := downN) (j := n)
    (fun i j _ => if e : i = p ∧ j = q then eqToHom (by rw [e.1, e.2]; rfl) else 0)

theorem summand_coordinate (h : p + q = n) :
    summand K L h ≫ coordinate K L h = 𝟙 _ := by
  rw [summand, HomologicalComplex.ιTensorObj, coordinate,
    HomologicalComplex.ι_mapBifunctorDesc, dif_pos ⟨rfl, rfl⟩]
  rfl

theorem summand_coordinate_ne {i j : ℕ} (hi : i + j = n) (h : p + q = n) (hne : i ≠ p) :
    summand K L hi ≫ coordinate K L h = 0 := by
  rw [summand, HomologicalComplex.ιTensorObj, coordinate,
    HomologicalComplex.ι_mapBifunctorDesc, dif_neg (fun e => hne e.1)]

open HomologicalComplex.mapBifunctor

private abbrev firstD (n : ℕ) := D₁ K L T downN (n + 1) n
private abbrev secondD (n : ℕ) := D₂ K L T downN (n + 1) n

private theorem first_zero (n : ℕ) :
    summand K L (zero_add (n + 1)) ≫ firstD K L n = 0 := by
  rw [summand, HomologicalComplex.ιTensorObj, firstD, ι_D₁, d₁_eq_zero _ _ _ _ _ _ _ (by decide)]

private theorem second_zero (n : ℕ) :
    summand K L (add_zero (n + 1)) ≫ secondD K L n = 0 := by
  rw [summand, HomologicalComplex.ιTensorObj, secondD, ι_D₂, d₂_eq_zero _ _ _ _ _ _ _ (by decide)]

private theorem first_succ (h : p + q = n) :
    summand K L (left h) ≫ firstD K L n =
      (K.d (p + 1) p ⊗ 𝟙 (L.X q)) ≫ summand K L h := by
  rw [summand, HomologicalComplex.ιTensorObj, firstD, ι_D₁,
    d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl) q n h, tensorHom_id]
  exact one_smul (ℤˣ) _

private theorem second_succ (h : p + q = n) :
    summand K L (right h) ≫ secondD K L n =
      (-1 : ℤ) ^ p • ((𝟙 (K.X p) ⊗ L.d (q + 1) q) ≫ summand K L h) := by
  rw [summand, HomologicalComplex.ιTensorObj, secondD, ι_D₂,
    d₂_eq _ _ _ _ p (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) n h, id_tensorHom]
  change (-1 : ℤˣ) ^ p • _ = _
  rw [Units.smul_def, Units.val_pow_eq_pow_val]
  rfl

end Tensor

variable (X Y : SimplicialObject (ModuleCat.{u} R))

/-- In degree n, sum the cuts into the actual tensor complex. -/
def degreeMap (n : ℕ) :
    (chains (pointwise X Y)).X n ⟶ (totalTensor (chains X) (chains Y)).X n :=
  sumCuts n fun _ _ h => normalizedCut X Y h ≫ summand (chains X) (chains Y) h

theorem degreeMap_coordinate (h : p + q = n) :
    degreeMap X Y n ≫ coordinate (chains X) (chains Y) h = normalizedCut X Y h := by
  let i : Fin (n + 1) := ⟨p, by omega⟩
  rw [degreeMap, sumCuts, sum_comp, Finset.sum_eq_single i]
  · have he : n - i.val = q := by dsimp [i]; omega
    dsimp only [i] at he ⊢
    subst q
    rw [Category.assoc, summand_coordinate, Category.comp_id]
  · intro j _ hji
    have hn : j.val ≠ p := fun he => hji (Fin.ext he)
    rw [Category.assoc, summand_coordinate_ne _ _ _ h hn, comp_zero]
  · simp

private theorem sumCuts_comp {A B C : ModuleCat.{u} R} (n : ℕ)
    (f : ∀ p q : ℕ, p + q = n → (A ⟶ B)) (g : B ⟶ C) :
    sumCuts n f ≫ g = sumCuts n (fun p q h => f p q h ≫ g) := by
  rw [sumCuts, sumCuts, sum_comp]

/-- The total differential splits into the horizontal and vertical sums.
Removing the zero endpoint from each puts both over the cuts of n. -/
theorem degreeMap_comm (n : ℕ) :
    degreeMap X Y (n + 1) ≫ (totalTensor (chains X) (chains Y)).d (n + 1) n =
      (chains (pointwise X Y)).d (n + 1) n ≫ degreeMap X Y n := by
  change degreeMap X Y (n + 1) ≫
    (firstD (chains X) (chains Y) n + secondD (chains X) (chains Y) n) = _
  rw [comp_add, degreeMap, degreeMap, sumCuts_comp, sumCuts_comp, sumCuts_left, sumCuts_right]
  simp only [Category.assoc, first_zero, second_zero, comp_zero,
    zero_add, add_zero]
  rw [sumCuts, sumCuts, sumCuts, comp_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val + (n - i.val) = n := by omega
  rw [first_succ _ _ hi, second_succ _ _ hi, comp_zsmul]
  rw [← Category.assoc ((chains (pointwise X Y)).d _ _), normalizedCut_d,
    add_comp, zsmul_comp, Category.assoc, Category.assoc]

/-- Alexander–Whitney as a chain map from the normalized pointwise tensor
to Mathlib's total tensor of the normalized complexes. -/
def chainMap : chains (pointwise X Y) ⟶ totalTensor (chains X) (chains Y) where
  f := degreeMap X Y
  comm' i j := by
    rintro (rfl : j + 1 = i)
    exact degreeMap_comm X Y j

theorem chainMap_coordinate (h : p + q = n) :
    (chainMap X Y).f n ≫ coordinate (chains X) (chains Y) h = normalizedCut X Y h :=
  degreeMap_coordinate X Y h

/-- The map on total tensor complexes induced by chain maps in each variable. -/
abbrev totalTensorMap {K L K' L' : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') : totalTensor K L ⟶ totalTensor K' L' :=
  HomologicalComplex.tensorHom f g

theorem summand_naturality {K L K' L' : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (h : p + q = n) :
    summand K L h ≫ (totalTensorMap f g).f n =
      (f.f p ⊗ g.f q) ≫ summand K' L' h := by
  rw [summand, HomologicalComplex.ιTensorObj, totalTensorMap, HomologicalComplex.tensorHom,
    HomologicalComplex.ι_mapBifunctorMap, tensorHom_def, Category.assoc]
  rfl

open AlgebraicTopology in
/-- Naturality of the assembled chain map in both simplicial modules. -/
theorem chainMap_naturality {X' Y' : SimplicialObject (ModuleCat.{u} R)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (normalizedMooreComplex _).map (pointwiseMap X Y f g) ≫ chainMap X' Y' =
      chainMap X Y ≫ totalTensorMap ((normalizedMooreComplex _).map f)
        ((normalizedMooreComplex _).map g) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, chainMap, degreeMap, sumCuts, comp_sum, sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Category.assoc, normalizedCut_naturality, Category.assoc,
    Category.assoc, summand_naturality]

end GLCFoundations.AlexanderWhitney
