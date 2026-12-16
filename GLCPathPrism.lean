import GLCEndpointPath

/-!
# Integrating a simplicial homotopy on free normalized chains

For the simplex numbered i of the prism use the degeneracy σᵢ and the
time coordinate with i+1 zeros. On normalized input, only the two
diagonal faces and the zeroth face contribute to its boundary.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Preadditive Limits
open AlgebraicTopology AlgebraicTopology.DoldKan
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.PathPrism
open AlexanderWhitney PathExtension SimplicialModule EndpointPath

variable {k : Type u} [Field k] {S : SSet.{u}}
  {Y : SimplicialObject (ModuleCat.{u} k)}

abbrev free (k : Type u) [Field k] (S : SSet.{u}) : SimplicialObject (ModuleCat.{u} k) := S ⋙ ModuleCat.free k

def linear (a : S ⟶ underlying Y) : free k S ⟶ Y where
  app j := ModuleCat.freeDesc (a.app j)
  naturality i j f := by
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc (M := Y.obj j) (a.app j)
        ((ModuleCat.free k).map (S.map f) (ModuleCat.freeMk x)) =
      Y.map f (ModuleCat.freeDesc (M := Y.obj i) (a.app i) (ModuleCat.freeMk x))
    rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    exact congrFun (a.naturality f) x

variable (h : S ⊗ I ⟶ underlying Y) {n : ℕ}
private def time (n r : ℕ) : I.{u} _⦋n⦌ :=
  SSet.stdSimplex.objMk ⟨fun x => if x.val < r then 0 else 1, by
    intro a b hab
    change (if a.val < r then (0 : Fin 2) else 1) ≤ (if b.val < r then 0 else 1)
    split_ifs <;> omega⟩

private theorem time_face (r : ℕ) (j : Fin (n+2)) :
    I.δ j (time.{u} (n+1) (r+1)) = time n (if j.val ≤ r then r else r+1) := by
  apply SSet.stdSimplex.ext
  intro x
  change (if (j.succAbove x).val < r+1 then (0 : Fin 2) else 1) =
    if x.val < (if j.val ≤ r then r else r+1) then 0 else 1
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ] at * <;> omega

private def slice (t : I.{u} _⦋n⦌) : (free k S) _⦋n⦌ ⟶ Y _⦋n⦌ :=
  ModuleCat.freeDesc (fun x => h.app _ (x, t))

private theorem slice_face (t : I.{u} _⦋n+1⦌) (j : Fin (n+2)) :
    slice h t ≫ Y.δ j = (free k S).δ j ≫ slice h (I.δ j t) := by
  apply ModuleCat.free_hom_ext
  intro x
  change Y.δ j (ModuleCat.freeDesc (M := Y _⦋n+1⦌) (fun z => h.app _ (z,t)) (ModuleCat.freeMk x)) =
    ModuleCat.freeDesc (M := Y _⦋n⦌) (fun z => h.app _ (z,I.δ j t))
      ((ModuleCat.free k).map (S.δ j) (ModuleCat.freeMk x))
  rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  exact (congrFun (h.naturality (SimplexCategory.δ j).op) (x,t)).symm

private def term (i : Fin (n+1)) : (chains (free k S)).X n ⟶ Y _⦋n+1⦌ :=
  includeN (free k S) n ≫ (free k S).σ i ≫ slice h (time _ (i.val+1))

private def level (n r : ℕ) : (chains (free k S)).X n ⟶ Y _⦋n⦌ :=
  includeN (free k S) n ≫ slice h (time n r)

private theorem diagonal (i : Fin (n+1)) :
    term h i ≫ Y.δ i.castSucc = level h n i.val := by
  rw [term, Category.assoc, Category.assoc, slice_face, time_face, if_pos (by simp),
    (free k S).δ_comp_σ_self_assoc]
  rfl

private theorem adjacent (i : Fin (n+1)) :
    term h i ≫ Y.δ i.succ = level h n (i.val+1) := by
  rw [term, Category.assoc, Category.assoc, slice_face, time_face, if_neg (by simp),
    (free k S).δ_comp_σ_succ_assoc]
  rfl

private theorem first_term (i : Fin (n+1)) :
    term h i.succ ≫ Y.δ 0 =
      (chains (free k S)).d (n+1) n ≫ term h i := by
  have e : (chains (free k S)).d (n+1) n ≫ includeN (free k S) n =
      includeN (free k S) (n+1) ≫ (free k S).δ 0 := by
    rw [includeN, includeN, inclusionOfMooreComplexMap_f, inclusionOfMooreComplexMap_f,
      normalizedMooreComplex_objD]
    cases n <;> simp [NormalizedMooreComplex.objD, NormalizedMooreComplex.objX]
  rw [term, Category.assoc, Category.assoc, slice_face, time_face, if_pos (by simp),
    show (0 : Fin (n+3)) = Fin.castSucc (0 : Fin (n+2)) from rfl,
    (free k S).δ_comp_σ_of_le_assoc (i := 0) (j := i) (by simp),
    term, ← Category.assoc _ (includeN _ _), e, Category.assoc]
  rfl

private theorem other (i : Fin (n+2)) (j : Fin (n+2))
    (h₁ : j.succ ≠ i.castSucc) (h₂ : j ≠ i) : term h i ≫ Y.δ j.succ = 0 := by
  let D := free k S
  have e (r : Fin (n+1)) : includeN D (n+1) ≫ D.δ r.succ = 0 :=
    HigherFacesVanish.inclusionOfMooreComplexMap (X := D) n r (by omega)
  rw [term, Category.assoc, Category.assoc, slice_face]
  rcases lt_or_gt_of_ne h₂ with hj | hj
  · let r : Fin (n+1) := ⟨i.val-1, by omega⟩
    let s : Fin (n+1) := ⟨j.val, by omega⟩
    have hi : i = r.succ := Fin.ext (by simp [r]; omega)
    have hj' : j.succ = s.succ.castSucc := rfl
    have hs : s.succ ≤ r.castSucc := by
      have hh : j.val+1 ≠ i.val := fun e => h₁ (Fin.ext e)
      simp only [Fin.le_def, Fin.val_succ, Fin.coe_castSucc, s, r]
      omega
    rw [hi, hj', D.δ_comp_σ_of_le_assoc hs, ← Category.assoc, e, zero_comp]
  · let r : Fin (n+1) := ⟨i.val, by omega⟩
    let s : Fin (n+1) := ⟨j.val-1, by omega⟩
    have hi : i = r.castSucc := rfl
    have hj' : j = s.succ := Fin.ext (by simp [s]; omega)
    have hs : r.castSucc < s.succ := by
      simp only [Fin.lt_def, Fin.val_succ, Fin.coe_castSucc, s, r]
      omega
    rw [hi, hj', D.δ_comp_σ_of_gt_assoc hs, ← Category.assoc, e, zero_comp]

private theorem initial (n : ℕ) :
    term h (0 : Fin (n+1)) ≫ AlternatingFaceMapComplex.objD Y n =
      level h n 0 - level h n 1 := by
  simp only [AlternatingFaceMapComplex.objD, comp_sum, comp_zsmul]
  rw [Fin.sum_univ_succ, Finset.sum_eq_single (0 : Fin (n+1))]
  · have e : term h (0 : Fin (n+1)) ≫ Y.δ 0 = level h n 0 := diagonal h 0
    simp [e, adjacent, sub_eq_add_neg]
    exact adjacent h (0 : Fin (n+1))
  · intro i _ hi
    cases n with
    | zero => exact (hi (Fin.ext (by simp))).elim
    | succ n => rw [other h _ _ (by simp) hi, smul_zero]
  · simp

private theorem boundary (i : Fin (n+1)) :
    term h i.succ ≫ AlternatingFaceMapComplex.objD Y (n+1) =
      (chains (free k S)).d (n+1) n ≫ term h i +
        (-1 : ℤ) ^ (i.val+1) • (level h (n+1) (i.val+1) - level h (n+1) (i.val+2)) := by
  simp only [AlternatingFaceMapComplex.objD, comp_sum, comp_zsmul]
  rw [Fin.sum_univ_succ, first_term, Fin.val_zero, pow_zero, one_smul]
  congr 1
  let a := (-1 : ℤ) ^ (i.val+1) • level h (n+1) (i.val+1)
  let b := (-1 : ℤ) ^ (i.val+2) • level h (n+1) (i.val+2)
  trans ∑ j : Fin (n+2), ((if j = i.castSucc then a else 0) + (if j = i.succ then b else 0))
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i.castSucc
    · subst j
      rw [if_pos rfl, if_neg (Fin.ne_of_lt (Fin.castSucc_lt_succ i)), add_zero,
        show i.castSucc.succ = i.succ.castSucc from rfl, diagonal]
      rfl
    by_cases hj' : j = i.succ
    · subst j
      rw [if_neg hj, if_pos rfl, zero_add, adjacent]
      rfl
    rw [if_neg hj, if_neg hj', other h _ _ (by
      intro e
      exact hj (Fin.succ_injective _ e)) hj', smul_zero, zero_add]
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, a, b,
      smul_sub, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg, smul_add, smul_neg, neg_add]

private def total (n : ℕ) : (chains (free k S)).X n ⟶ Y _⦋n+1⦌ :=
  ∑ i : Fin (n+1), (-1 : ℤ)^i.val • term h i

private theorem telescope {M : Type*} [AddCommGroup M] (f : ℕ → M) (n : ℕ) :
    ∑ i : Fin n, (f i.val - f (i.val+1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, ih, sub_add_sub_cancel]

private theorem total_succ (n : ℕ) :
    (chains (free k S)).d (n+1) n ≫ total h n +
      total h (n+1) ≫ AlternatingFaceMapComplex.objD Y (n+1) =
        level h (n+1) 0 - level h (n+1) (n+2) := by
  have e (i : Fin (n+1)) :
      (-1 : ℤ)^i.succ.val • (term h i.succ ≫ AlternatingFaceMapComplex.objD Y (n+1)) =
        -((-1 : ℤ)^i.val • ((chains (free k S)).d (n+1) n ≫ term h i)) +
        (level h (n+1) (i.val+1) - level h (n+1) (i.val+2)) := by
    rw [boundary, Fin.val_succ, smul_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul, pow_succ, mul_neg_one, neg_smul]
  simp only [total, comp_sum, comp_zsmul, sum_comp, zsmul_comp]
  rw [Fin.sum_univ_succ (n := n+1), initial, Fin.val_zero, pow_zero, one_smul]
  simp only [e, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [telescope (fun r => level h (n+1) (r+1)) (n+1)]
  abel

local notation "N" => normalizedMooreComplex _

private theorem endpoints (n : ℕ) :
    (level h n 0 - level h n (n+1)) ≫ project Y n =
      ((N).map (linear (endpoint S 1 ≫ h))).f n -
        ((N).map (linear (endpoint S 0 ≫ h))).f n := by
  have e₁ : time.{u} n 0 = SSet.stdSimplex.const 1 1 _ := by
    apply SSet.stdSimplex.ext
    intro i
    change (if i.val < 0 then (0 : Fin 2) else 1) = 1
    simp
  have e₀ : time.{u} n (n+1) = SSet.stdSimplex.const 1 0 _ := by
    apply SSet.stdSimplex.ext
    intro i
    change (if i.val < n+1 then (0 : Fin 2) else 1) = 0
    exact if_pos i.isLt
  have e (a : S ⟶ underlying Y) :
      (includeN (free k S) n ≫ (linear a).app (op ⦋n⦌)) ≫ project Y n =
        ((N).map (linear a)).f n := by
    rw [Category.assoc, project_naturality, ← Category.assoc, includeN_project, Category.id_comp]
  rw [sub_comp, level, level, e₁, e₀]
  exact congrArg₂ (· - ·) (e (endpoint S 1 ≫ h)) (e (endpoint S 0 ≫ h))

/-- The signed prism goes from the final to the initial chain map. -/
def prism : Homotopy ((N).map (linear (endpoint S 1 ≫ h)))
    ((N).map (linear (endpoint S 0 ≫ h))) where
  hom i j := if e : i+1 = j then total h i ≫ project Y (i+1) ≫
    eqToHom (congrArg (chains Y).X e) else 0
  zero i j h' := dif_neg h'
  comm := by
    intro i
    rw [Homotopy.prevD_chainComplex, dif_pos rfl, eqToHom_refl, Category.comp_id,
      Category.assoc, ← project_d, ← sub_eq_iff_eq_add, ← endpoints]
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add (_ ≫ _ ≫ _), ← Category.assoc, total,
        Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, initial]
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, dif_pos rfl, eqToHom_refl,
        Category.comp_id, ← Category.assoc, ← Category.assoc, ← add_comp, total_succ]

theorem linear_zero : (N).map (linear (zeroOn Y S)) = 0 := by
  ext1 n
  have hz : (linear (zeroOn Y S)).app (op ⦋n⦌) = 0 := by
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc (M := Y _⦋n⦌) ((zeroOn Y S).app _) (ModuleCat.freeMk x) = 0
    rw [ModuleCat.freeDesc_apply]
    rfl
  have e := project_naturality (free k S) (linear (zeroOn Y S)) n
  rw [hz, zero_comp] at e
  rw [← Category.id_comp (((N).map (linear (zeroOn Y S))).f n),
    ← includeN_project (free k S) n, Category.assoc, ← e, comp_zero]
  rfl

def generators (k : Type u) [Field k] (S : SSet.{u}) : S ⟶ underlying (free k S) where
  app _ x := ModuleCat.freeMk x
  naturality i j f := by
    funext x
    exact (ModuleCat.free_map_apply (R := k) (S.map f) x).symm

theorem generators_linear (a : S ⟶ underlying Y) : generators k S ≫ underlyingMap (linear a) = a := by
  apply NatTrans.ext
  funext j x
  exact ModuleCat.freeDesc_apply (M := Y.obj j) (a.app j) x

/-- Time coordinate of the i-th simplex of the prism. -/
abbrev step (i : Fin (n+1)) : I.{u} _⦋n+1⦌ := time (n+1) (i.val+1)

/-- Evaluate a pulled-back prism on the generators before normalizing the input. -/
theorem prism_formula {T : SSet.{u}} (v : T ⟶ S) (n : ℕ) {M : ModuleCat.{u} k}
    (R : (chains Y).X (n+1) ⟶ M) (Z : (free k T) _⦋n⦌ ⟶ M)
    (e : ∀ x : T _⦋n⦌, ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
        (project Y (n+1) ≫ R).hom (((v ▷ I) ≫ h).app _ (T.σ i x, step i)) =
      Z.hom (ModuleCat.freeMk x)) :
    ((N).map (CategoryTheory.whiskerRight v (ModuleCat.free k))).f n ≫
      (prism h).hom n (n+1) ≫ R = includeN (free k T) n ≫ Z := by
  let U : free k T ⟶ free k S := CategoryTheory.whiskerRight v (ModuleCat.free k)
  let W (i : Fin (n+1)) := U.app (op ⦋n⦌) ≫ (free k S).σ i ≫ slice h (step i) ≫
    project Y (n+1) ≫ R
  have he : ∑ i : Fin (n+1), (-1 : ℤ)^i.val • W i = Z := by
    apply ModuleCat.free_hom_ext
    intro x
    change (∑ i : Fin (n+1), (-1 : ℤ)^i.val • W i).hom (ModuleCat.freeMk x) = Z.hom (ModuleCat.freeMk x)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply, ← e x]
    apply Finset.sum_congr rfl
    intro i _
    rw [ModuleCat.hom_smul, LinearMap.smul_apply]
    congr 1
    change (project Y (n+1) ≫ R).hom
      (ModuleCat.freeDesc (M := Y _⦋n+1⦌) (fun z => h.app _ (z,step i))
        ((ModuleCat.free k).map (S.σ i) ((ModuleCat.free k).map (v.app _) (ModuleCat.freeMk x)))) =
      (project Y (n+1) ≫ R).hom (h.app _ (v.app _ (T.σ i x),step i))
    rw [ModuleCat.free_map_apply, ModuleCat.free_map_apply, ModuleCat.freeDesc_apply,
      show v.app _ (T.σ i x) = S.σ i (v.app _ x) from
        congrFun (v.naturality (SimplexCategory.σ i).op) x]
  rw [← he]
  simp only [prism, dif_pos, eqToHom_refl, Category.comp_id, total, term, sum_comp, comp_sum,
    zsmul_comp, comp_zsmul, Category.assoc, W, step, U]
  simp only [← Category.assoc, include_natural]

end GLCFoundations.PathPrism
