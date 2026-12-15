import GLCAlexanderWhitneyTotal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Associativity of normalized Alexander–Whitney cuts

Nested interval restrictions agree before projection. Factorization through
normalization removes the intermediate projection. Each parenthesization
then gives the same three normalized factors in every tridegree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicTopology Preadditive
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.AlexanderWhitney

variable {p q r i j n : ℕ}

/-- The two orders of cutting give the same three subintervals. -/
theorem triple_intervals (a : p + q = i) (b : i + r = n) (c : q + r = j)
    (d : p + j = n) :
    front a ≫ front b = front d ∧
    back a ≫ front b = front c ≫ back d ∧
    back b = back c ≫ back d := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> dsimp [front, back, SimplexCategory.subinterval]
  omega

variable {R : Type u} [CommRing R] (X Y Z : SimplicialObject (ModuleCat.{u} R))

/-- The associator in the pointwise functor category. -/
abbrev pointwiseAssoc : pointwise (pointwise X Y) Z ≅ pointwise X (pointwise Y Z) :=
  MonoidalCategoryStruct.associator (C := SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R) X Y Z

/-- Cutting the front interval a second time agrees with cutting the
back interval a second time, with normalized factors on both sides. -/
theorem normalizedCut_assoc (a : p + q = i) (b : i + r = n) (c : q + r = j)
    (d : p + j = n) :
    normalizedCut (pointwise X Y) Z b ≫
        (normalizedCut X Y a ⊗ 𝟙 ((chains Z).X r)) ≫
        (α_ ((chains X).X p) ((chains Y).X q) ((chains Z).X r)).hom =
      ((normalizedMooreComplex _).map (pointwiseAssoc X Y Z).hom).f n ≫
        normalizedCut X (pointwise Y Z) d ≫
        (𝟙 ((chains X).X p) ⊗ normalizedCut Y Z c) := by
  haveI : IsSplitEpi (project (pointwise (pointwise X Y) Z) n) :=
    ⟨⟨_, includeN_project _ n⟩⟩
  rw [← cancel_epi (project (pointwise (pointwise X Y) Z) n),
    ← Category.assoc, factorization, ← Category.assoc (project _ n), ← project_naturality,
    Category.assoc ((pointwiseAssoc X Y Z).hom.app _), ← Category.assoc (project _ n), factorization]
  rw [projectedCut, projectedCut, ← Category.assoc, ← tensor_comp, ← tensor_comp,
    Category.assoc _ (project (pointwise X Y) _), factorization,
    Category.assoc _ (project (pointwise Y Z) _), factorization,
    Category.comp_id, Category.comp_id]
  change (((X.map (front b).op ⊗ Y.map (front b).op) ≫ projectedCut X Y a) ⊗ _) ≫ _ =
    (α_ (X _⦋n⦌) (Y _⦋n⦌) (Z _⦋n⦌)).hom ≫
      (_ ⊗ ((Y.map (back d).op ⊗ Z.map (back d).op) ≫ projectedCut Y Z c))
  obtain ⟨hf, hm, hb⟩ := triple_intervals a b c d
  simp only [projectedCut, ← tensor_comp, ← Category.assoc, ← Functor.map_comp,
    ← op_comp, hf, hm, ← hb, associator_naturality]

local instance : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g

local instance (A : ModuleCat.{u} R) :
    ((curriedTensor (ModuleCat R)).obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

open Limits

local instance (A : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{0,0} ((curriedTensor (ModuleCat R)).obj A) :=
  inferInstanceAs (PreservesColimitsOfSize.{0,0} (tensorLeft A))

local instance (A : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{0,0} ((curriedTensor (ModuleCat R)).flip.obj A) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A)

variable (K L M : ChainComplex (ModuleCat.{u} R) ℕ)

/-- Mathlib's chain complex associator, using preservation of coproducts
by the two tensor functors on modules. -/
abbrev totalAssoc : totalTensor (totalTensor K L) M ≅ totalTensor K (totalTensor L M) :=
  HomologicalComplex.associator K L M

theorem summand_assoc (a : p + q = i) (b : i + r = n) (c : q + r = j)
    (d : p + j = n) :
    (summand K L a ⊗ 𝟙 (M.X r)) ≫ summand (totalTensor K L) M b ≫
        (totalAssoc K L M).hom.f n =
      (α_ (K.X p) (L.X q) (M.X r)).hom ≫
        (𝟙 (K.X p) ⊗ summand L M c) ≫ summand K (totalTensor L M) d := by
  subst i j
  rw [tensorHom_id, id_tensorHom, ← Category.assoc]
  exact HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso (ModuleCat R)) K L M
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q r n b

section Sums
variable {A : Type*} [AddCommMonoid A]

theorem sumCuts_zero (f : ∀ p q : ℕ, p + q = 0 → A) :
    sumCuts 0 f = f 0 0 rfl := by
  simp [sumCuts]

theorem sumCuts_add (n : ℕ) (f g : ∀ p q : ℕ, p + q = n → A) :
    sumCuts n (fun p q h => f p q h + g p q h) = sumCuts n f + sumCuts n g := by
  simp only [sumCuts, Finset.sum_add_distrib]

/-- Reindex the two orders of summation by separating off the face p = 0. -/
theorem sumCuts_assoc (n : ℕ) (f : ∀ p q r : ℕ, p + q + r = n → A) :
    sumCuts n (fun i r b => sumCuts i (fun p q a => f p q r (by omega))) =
    sumCuts n (fun p j d => sumCuts j (fun q r c => f p q r (by omega))) := by
  induction n with
  | zero => simp only [sumCuts_zero]
  | succ n ih =>
    rw [sumCuts_left, sumCuts_zero, sumCuts_left n (fun p j d =>
      sumCuts j (fun q r c => f p q r (by omega)))]
    simp only [sumCuts_left, sumCuts_add, add_assoc]
    exact congrArg (fun t => f 0 0 (n + 1) (by omega) +
      (sumCuts n (fun q r h => f 0 (q + 1) r (by omega)) + t))
      (ih (fun p q r h => f (p + 1) q r (by omega)))

private theorem nested_sums (n : ℕ)
    (f : ∀ i r : ℕ, i + r = n → ∀ p q : ℕ, p + q = i → A)
    (g : ∀ p j : ℕ, p + j = n → ∀ q r : ℕ, q + r = j → A)
    (he : ∀ p q r i j : ℕ, ∀ (a : p + q = i) (b : i + r = n) (c : q + r = j)
      (d : p + j = n), f i r b p q a = g p j d q r c) :
    sumCuts n (fun i r b => sumCuts i (f i r b)) =
    sumCuts n (fun p j d => sumCuts j (g p j d)) := by
  have aux {k : ℕ} {u v : ∀ x y : ℕ, x + y = k → A}
      (huv : ∀ x y h, u x y h = v x y h) : sumCuts k u = sumCuts k v := by
    rw [show u = v from funext fun x => funext fun y => funext (huv x y)]
  refine Eq.trans ?_ (Eq.trans (sumCuts_assoc n (fun p q r h =>
    f (p + q) r h p q rfl)) ?_)
  · apply aux
    intro i r b
    apply aux
    intro p q a
    subst i
    rfl
  · apply aux
    intro p j d
    apply aux
    intro q r c
    exact he p q r _ j rfl _ c d

end Sums

set_option maxHeartbeats 650000 in
/-- The two iterated Alexander–Whitney maps agree after applying the
pointwise and total tensor associators. -/
theorem chainMap_assoc :
    chainMap (pointwise X Y) Z ≫ totalTensorMap (chainMap X Y) (𝟙 (chains Z)) ≫
        (totalAssoc (chains X) (chains Y) (chains Z)).hom =
      (normalizedMooreComplex _).map (pointwiseAssoc X Y Z).hom ≫
        chainMap X (pointwise Y Z) ≫ totalTensorMap (𝟙 (chains X)) (chainMap Y Z) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, chainMap, degreeMap,
    sumCuts, sum_comp, comp_sum, Category.assoc]
  simp only [reassoc_of% summand_naturality, degreeMap, sumCuts,
    summand_naturality, HomologicalComplex.id_f, Category.assoc, sum_tensor, tensor_sum,
    sum_comp, comp_sum, comp_tensor_id, id_tensor_comp]
  refine nested_sums n
    (fun i r b p q a => normalizedCut (pointwise X Y) Z b ≫
      (normalizedCut X Y a ⊗ 𝟙 ((chains Z).X r)) ≫
      (summand (chains X) (chains Y) a ⊗ 𝟙 ((chains Z).X r)) ≫
      summand (totalTensor (chains X) (chains Y)) (chains Z) b ≫
      (totalAssoc (chains X) (chains Y) (chains Z)).hom.f n)
    (fun p j d q r c => ((normalizedMooreComplex _).map (pointwiseAssoc X Y Z).hom).f n ≫
      normalizedCut X (pointwise Y Z) d ≫
      (𝟙 ((chains X).X p) ⊗ normalizedCut Y Z c) ≫
      (𝟙 ((chains X).X p) ⊗ summand (chains Y) (chains Z) c) ≫
      summand (chains X) (totalTensor (chains Y) (chains Z)) d) ?_
  intro p q r i j a b c d
  dsimp only
  rw [summand_assoc (chains X) (chains Y) (chains Z) a b c d,
    reassoc_of% (normalizedCut_assoc X Y Z a b c d)]

open scoped TensorProduct

/-- A preimage of x ⊗ t under the (1,2) cut, with the first edge
extended constantly and the triangle repeated at its first vertex. -/
def edgeTriangle (x : (chains X).X 1) (t : (chains Y).X 2) :=
  normalizedPair X Y ((X.σ 2).hom ((X.σ 1).hom ((includeN X 1).hom x)))
    ((Y.σ 0).hom ((includeN Y 2).hom t))

theorem normalizedCut_edgeTriangle (x : (chains X).X 1) (t : (chains Y).X 2) :
    (normalizedCut X Y (show 1 + 2 = 3 from rfl)).hom (edgeTriangle X Y x t) =
      x ⊗ₜ[R] t := by
  have hf : front (show 1 + 2 = 3 from rfl) ≫
      SimplexCategory.σ 2 ≫ SimplexCategory.σ 1 = 𝟙 _ := by
    ext u
    fin_cases u <;> rfl
  have hb : back (show 1 + 2 = 3 from rfl) ≫ SimplexCategory.σ 0 = 𝟙 _ := by
    ext u
    fin_cases u <;> rfl
  have hx : includeN X 1 ≫ X.σ 1 ≫ X.σ 2 ≫
      X.map (front (show 1 + 2 = 3 from rfl)).op ≫ project X 1 = 𝟙 _ := by
    rw [← Category.assoc] at hf
    simp only [SimplicialObject.σ, ← Category.assoc, ← Functor.map_comp,
      ← op_comp, hf, op_id]
    rw [X.map_id, Category.comp_id, includeN_project]
  have ht : includeN Y 2 ≫ Y.σ 0 ≫
      Y.map (back (show 1 + 2 = 3 from rfl)).op ≫ project Y 2 = 𝟙 _ := by
    rw [← Category.assoc (Y.σ _)]
    change includeN Y 2 ≫ (Y.map _ ≫ Y.map _) ≫ project Y 2 = _
    rw [← Y.map_comp, ← op_comp, hb, op_id, Y.map_id, Category.id_comp, includeN_project]
  rw [edgeTriangle, normalizedCut_pair]
  exact congrArg₂ (fun a b => a ⊗ₜ[R] b)
    (congrArg (fun f => ModuleCat.Hom.hom f x) hx)
    (congrArg (fun f => ModuleCat.Hom.hom f t) ht)


/-- A coordinate of a tensor map only uses the indicated component
of each input map. -/
theorem coordinate_naturality {K L K' L' : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (h : p + q = n) :
    (totalTensorMap f g).f n ≫ coordinate K' L' h =
      coordinate K L h ≫ (f.f p ⊗ g.f q) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hi
  change i + j = n at hi
  change summand K L hi ≫ _ = summand K L hi ≫ _
  rw [← Category.assoc, summand_naturality, Category.assoc, ← Category.assoc (summand _ _ hi)]
  by_cases he : i = p
  · have hj : j = q := by omega
    subst i j
    rw [summand_coordinate, summand_coordinate, Category.id_comp, Category.comp_id]
  · rw [summand_coordinate_ne _ _ hi h he, summand_coordinate_ne _ _ hi h he,
      comp_zero, zero_comp]

/-- The (p,q,r) projection of the right-associated iterated chain map. -/
theorem chainMap_triple_coordinate (c : q + r = j) (d : p + j = n) :
    (chainMap X (pointwise Y Z) ≫ totalTensorMap (𝟙 (chains X)) (chainMap Y Z)).f n ≫
        coordinate (chains X) (totalTensor (chains Y) (chains Z)) d ≫
        (𝟙 ((chains X).X p) ⊗ coordinate (chains Y) (chains Z) c) =
      normalizedCut X (pointwise Y Z) d ≫
        (𝟙 ((chains X).X p) ⊗ normalizedCut Y Z c) := by
  rw [HomologicalComplex.comp_f, Category.assoc, reassoc_of% coordinate_naturality,
    ← Category.assoc, chainMap_coordinate, ← tensor_comp, chainMap_coordinate,
    HomologicalComplex.id_f, Category.id_comp]

end GLCFoundations.AlexanderWhitney
