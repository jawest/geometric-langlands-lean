import GLCTorusTwoResolution
import Mathlib.RingTheory.Regular.RegularSequence

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
namespace GLCTorusRegularCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open GLCTorusFrame GLCTorusConormal
variable (k : Type u) [Field k] (n : ℕ)

/-- Subset of the ordered Laurent coordinate equations. -/
def coord (i : Fin n) : R k n := χ k (axis i) - 1

def coordIdeal (s : Finset (Fin n)) : Ideal (R k n) :=
  Ideal.span (coord k n '' (s : Set (Fin n)))

theorem coord_mem (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    coord k n i ∈ coordIdeal k n s := Ideal.subset_span ⟨i,hi,rfl⟩

theorem coord_ne_zero (i : Fin n) : coord k n i ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  have hn : (axis i : W n) ≠ 0 := by
    intro h
    have h' := congrFun h i
    norm_num [axis] at h'
  change Finsupp.single (axis i) (1 : k) = Finsupp.single (0 : W n) 1 at eq
  have h := congrArg (fun f : W n →₀ k => f (axis i)) eq
  simp [Finsupp.single_apply, Ne.symm hn] at h

def congrWeights (J : Ideal (R k n)) : AddSubgroup (W n) where
  carrier := {w | χ k w - 1 ∈ J}
  zero_mem' := by rw [Set.mem_setOf_eq, χ_zero, sub_self]; exact J.zero_mem
  add_mem' {x y} hx hy := by
    change χ k (x+y) - 1 ∈ J
    rw [χ_add]
    have eq : χ k x * χ k y - 1 = χ k x * (χ k y - 1) + (χ k x - 1) := by ring
    rw [eq]
    exact J.add_mem (J.mul_mem_left _ hy) hx
  neg_mem' {x} hx := by
    change χ k (-x) - 1 ∈ J
    have e : χ k (-x) * χ k x = 1 := by rw [← χ_add, neg_add_cancel, χ_zero]
    have eq : χ k (-x) - 1 = -(χ k (-x) * (χ k x - 1)) := by rw [mul_sub, mul_one, e]; ring
    rw [eq]
    exact J.neg_mem (J.mul_mem_left _ hx)

variable (s : Finset (Fin n))

def erase : W n →+ W n where
  toFun w i := if i ∈ s then 0 else w i
  map_zero' := by funext i; split <;> simp
  map_add' x y := by funext i; by_cases h : i ∈ s <;> simp [h]

theorem erase_axis_in (i : Fin n) (hi : i ∈ s) : erase n s (axis i) = 0 := by
  funext j
  by_cases e : j = i
  · subst j; simp [erase, hi]
  · simp [erase, axis, Pi.single_eq_of_ne e, Pi.single_eq_of_ne (Ne.symm e)]

theorem erase_axis_out (i : Fin n) (hi : i ∉ s) : erase n s (axis i) = axis i := by
  funext j
  by_cases e : j = i
  · subst j; simp [erase, hi]
  · simp [erase, axis, Pi.single_eq_of_ne e, Pi.single_eq_of_ne (Ne.symm e)]

theorem erase_idempotent (w : W n) : erase n s (erase n s w) = erase n s w := by
  funext i; by_cases h : i ∈ s <;> simp [erase,h]

theorem weight_split (w : W n) : w = (∑ i ∈ s, w i • axis i) + erase n s w := by
  funext j
  rw [Pi.add_apply, Finset.sum_apply]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j]
    · simp [axis, erase, hj]
    · intro i hi hne
      simp [axis, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Ne.symm hne)]
    · simp [hj]
  · have hz : ∑ i ∈ s, (w i • axis i : W n) j = 0 := Finset.sum_eq_zero fun i hi => by
      have e : i ≠ j := fun h => hj (h ▸ hi)
      simp [axis, Pi.single_eq_of_ne e, Pi.single_eq_of_ne (Ne.symm e)]
    rw [hz]
    simp [erase, hj]

def specialize : R k n →ₐ[k] R k n := pull k n (erase n s)

theorem specialize_χ (w : W n) : specialize k n s (χ k w) = χ k (erase n s w) :=
  pull_χ k n (erase n s) w

theorem erase_union (t : Finset (Fin n)) (w : W n) :
    erase n s (erase n t w) = erase n (s ∪ t) w := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [erase,hs,ht]

theorem specialize_union (t : Finset (Fin n)) :
    (specialize k n s).comp (specialize k n t) = specialize k n (s ∪ t) := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change specialize k n s (specialize k n t (χ k w)) = specialize k n (s ∪ t) (χ k w)
  simp only [specialize_χ, erase_union]

theorem specialize_coord_in (i : Fin n) (hi : i ∈ s) :
    specialize k n s (coord k n i) = 0 := by
  rw [coord, map_sub, specialize_χ, erase_axis_in n s i hi, χ_zero, map_one, sub_self]

theorem specialize_coord_out (i : Fin n) (hi : i ∉ s) :
    specialize k n s (coord k n i) = coord k n i := by
  rw [coord, map_sub, specialize_χ, erase_axis_out n s i hi, map_one]

theorem deleted_weight (w : W n) : (∑ i ∈ s, w i • axis i) ∈ congrWeights k n (coordIdeal k n s) := by
  apply AddSubgroup.sum_mem
  intro i hi
  apply AddSubgroup.zsmul_mem
  exact coord_mem k n s i hi

theorem specialize_diff (a : R k n) : a - specialize k n s a ∈ coordIdeal k n s := by
  induction a using AddMonoidAlgebra.induction_on with
  | hM w =>
    change χ k w - specialize k n s (χ k w) ∈ coordIdeal k n s
    rw [specialize_χ]
    nth_rewrite 1 [weight_split n s w]
    rw [χ_add]
    rw [show χ k (∑ i ∈ s, w i • axis i) * χ k (erase n s w) - χ k (erase n s w) =
      χ k (erase n s w) * (χ k (∑ i ∈ s, w i • axis i) - 1) by ring]
    exact Ideal.mul_mem_left _ _ (deleted_weight k n s w)
  | hadd a b ha hb =>
    rw [map_add, show a+b-(specialize k n s a+specialize k n s b) =
      (a-specialize k n s a)+(b-specialize k n s b) by ring]
    exact Ideal.add_mem _ ha hb
  | hsmul c a ha =>
    rw [map_smul, ← smul_sub, Algebra.smul_def]
    exact Ideal.mul_mem_left _ (algebraMap k (R k n) c) ha

theorem specialize_kernel : RingHom.ker (specialize k n s).toRingHom = coordIdeal k n s := by
  apply le_antisymm
  · intro a ha
    change specialize k n s a = 0 at ha
    simpa only [ha, sub_zero] using specialize_diff k n s a
  · rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨i,hi,rfl⟩
    exact specialize_coord_in k n s i hi

theorem specialize_idempotent : (specialize k n s).comp (specialize k n s) = specialize k n s := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change specialize k n s (specialize k n s (χ k w)) = specialize k n s (χ k w)
  rw [specialize_χ, specialize_χ, erase_idempotent]

theorem fresh_regular (j : Fin n) (hj : j ∉ s) (b : R k n)
    (hb : coord k n j * b ∈ coordIdeal k n s) : b ∈ coordIdeal k n s := by
  rw [← specialize_kernel] at hb ⊢
  change specialize k n s (coord k n j * b) = 0 at hb
  change specialize k n s b = 0
  rw [map_mul, specialize_coord_out k n s j hj] at hb
  exact (mul_eq_zero.mp hb).resolve_left (coord_ne_zero k n j)

theorem coord_membership (j : Fin n) : coord k n j ∈ coordIdeal k n s ↔ j ∈ s := by
  constructor
  · intro h
    by_contra hn
    rw [← specialize_kernel] at h
    change specialize k n s (coord k n j) = 0 at h
    rw [specialize_coord_out k n s j hn] at h
    exact coord_ne_zero k n j h
  · exact coord_mem k n s j

theorem coordIdeal_proper : coordIdeal k n s ≠ ⊤ := by
  intro h
  have hm : (1 : R k n) ∈ coordIdeal k n s := by rw [h]; exact Submodule.mem_top
  rw [← specialize_kernel] at hm
  change specialize k n s 1 = 0 at hm
  rw [map_one] at hm
  exact one_ne_zero hm

theorem coordIdeal_empty : coordIdeal k n ∅ = ⊥ := by simp [coordIdeal]

theorem erase_empty (w : W n) : erase n ∅ w = w := by funext i; simp [erase]

theorem erase_full (w : W n) : erase n Finset.univ w = 0 := by funext i; simp [erase]

theorem specialize_full : specialize k n Finset.univ =
    (Algebra.ofId k (R k n)).comp (augmentation k n) := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change specialize k n Finset.univ (χ k w) = algebraMap k (R k n) (augmentation k n (χ k w))
  rw [specialize_χ, erase_full, χ_zero, augmentation_χ, map_one]

theorem coordIdeal_full : coordIdeal k n Finset.univ = ideal k n := by
  rw [← specialize_kernel, specialize_full]
  ext x
  change algebraMap k (R k n) (augmentation k n x) = 0 ↔ augmentation k n x = 0
  constructor
  · intro hx
    exact (FaithfulSMul.algebraMap_injective k (R k n)) (by simpa using hx)
  · intro hx
    rw [hx,map_zero]

theorem coordIdeal_mono {t : Finset (Fin n)} (hst : s ⊆ t) :
    coordIdeal k n s ≤ coordIdeal k n t := by
  apply Ideal.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hst hi,rfl⟩

theorem coordIdeal_insert (j : Fin n) :
    coordIdeal k n (insert j s) = coordIdeal k n s ⊔ Ideal.span {coord k n j} := by
  apply le_antisymm
  · rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨i,hi,rfl⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h : Ideal.span {coord k n i} ≤ coordIdeal k n s ⊔ Ideal.span {coord k n i} := le_sup_right
      exact h (Ideal.mem_span_singleton_self _)
    · have h : coordIdeal k n s ≤ coordIdeal k n s ⊔ Ideal.span {coord k n j} := le_sup_left
      exact h (coord_mem k n s i hi)
  · apply sup_le
    · exact coordIdeal_mono k n s (Finset.subset_insert _ _)
    · rw [Ideal.span_le]
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact coord_mem k n _ j (Finset.mem_insert_self _ _)

abbrev Remaining := {i : Fin n // i ∉ s}
abbrev RemainingWeights := Remaining n s → ℤ
abbrev RemainingRing := AddMonoidAlgebra k (RemainingWeights n s)

def restrictWeight : W n →+ RemainingWeights n s where
  toFun w i := w i.val
  map_zero' := rfl
  map_add' _ _ := rfl

def extendWeight : RemainingWeights n s →+ W n where
  toFun w i := if h : i ∈ s then 0 else w ⟨i,h⟩
  map_zero' := by funext i; by_cases h : i ∈ s <;> simp [h]
  map_add' x y := by funext i; by_cases h : i ∈ s <;> simp [h]

theorem restrict_extend (w : RemainingWeights n s) : restrictWeight n s (extendWeight n s w) = w := by
  funext i
  simp [restrictWeight, extendWeight, i.property]

theorem extend_restrict (w : W n) : extendWeight n s (restrictWeight n s w) = erase n s w := by
  funext i
  by_cases h : i ∈ s <;> simp [restrictWeight, extendWeight, erase,h]

def project : R k n →ₐ[k] RemainingRing k n s :=
  AddMonoidAlgebra.mapDomainAlgHom k k (restrictWeight n s)

def sectionMap : RemainingRing k n s →ₐ[k] R k n :=
  AddMonoidAlgebra.mapDomainAlgHom k k (extendWeight n s)

theorem project_section : (project k n s).comp (sectionMap k n s) = AlgHom.id k _ := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change (project k n s) ((sectionMap k n s) (Finsupp.single w 1)) = Finsupp.single w 1
  simp [project,sectionMap,restrict_extend]

theorem section_project : (sectionMap k n s).comp (project k n s) = specialize k n s := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change (sectionMap k n s) ((project k n s) (χ k w)) = specialize k n s (χ k w)
  rw [specialize_χ]
  simp [project,sectionMap,χ,extend_restrict]

theorem project_surjective : Function.Surjective (project k n s) :=
  fun a => ⟨sectionMap k n s a, congrArg (fun g : RemainingRing k n s →ₐ[k] RemainingRing k n s => g a)
    (project_section k n s)⟩

theorem section_injective : Function.Injective (sectionMap k n s) := by
  intro a b h
  have e := congrArg (project k n s) h
  change ((project k n s).comp (sectionMap k n s)) a =
    ((project k n s).comp (sectionMap k n s)) b at e
  rw [project_section] at e
  exact e

theorem project_kernel : RingHom.ker (project k n s).toRingHom = coordIdeal k n s := by
  rw [← specialize_kernel]
  ext a
  change project k n s a = 0 ↔ specialize k n s a = 0
  rw [← section_project]
  change project k n s a = 0 ↔ sectionMap k n s (project k n s a) = 0
  constructor
  · intro h
    rw [h,map_zero]
  · intro h
    apply section_injective k n s
    rwa [map_zero]

/-- The actual quotient by any subset of coordinate equations is the remaining
Laurent character algebra, including the empty and full subsets. -/
def quotientRemaining : (R k n ⧸ coordIdeal k n s) ≃+* RemainingRing k n s :=
  (Ideal.quotEquivOfEq (project_kernel k n s).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (project k n s).toRingHom) (project_surjective k n s))

theorem quotient_domain : IsDomain (R k n ⧸ coordIdeal k n s) :=
  Equiv.isDomain (quotientRemaining k n s)

theorem quotientRemaining_mk (a : R k n) :
    quotientRemaining k n s (Ideal.Quotient.mk (coordIdeal k n s) a) = project k n s a := rfl

theorem quotient_mul_injective (j : Fin n) (hj : j ∉ s) :
    Function.Injective (fun b : R k n ⧸ coordIdeal k n s =>
      Ideal.Quotient.mk (coordIdeal k n s) (coord k n j) * b) := by
  intro a b e
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk (coordIdeal k n s) (coord k n j) * Ideal.Quotient.mk (coordIdeal k n s) x =
    Ideal.Quotient.mk (coordIdeal k n s) (coord k n j) * Ideal.Quotient.mk (coordIdeal k n s) y at e
  have hz : Ideal.Quotient.mk (coordIdeal k n s) (coord k n j * (x-y)) = 0 := by
    rw [mul_sub, map_sub, map_mul, map_mul, e, sub_self]
  have hm := fresh_regular k n s j hj (x-y) ((Ideal.Quotient.eq_zero_iff_mem).1 hz)
  have e' := (Ideal.Quotient.eq_zero_iff_mem).2 hm
  rwa [map_sub, sub_eq_zero] at e'

theorem quotient_coord_zero_iff (j : Fin n) :
    Ideal.Quotient.mk (coordIdeal k n s) (coord k n j) = 0 ↔ j ∈ s :=
  (Ideal.Quotient.eq_zero_iff_mem).trans (coord_membership k n s j)

theorem repeated_not_regular (j : Fin n) (hj : j ∈ s) :
    ¬ Function.Injective (fun b : R k n ⧸ coordIdeal k n s =>
      Ideal.Quotient.mk (coordIdeal k n s) (coord k n j) * b) := by
  intro h
  have e := h (a₁ := 0) (a₂ := 1) (by simp [(quotient_coord_zero_iff k n s j).2 hj])
  have hz : Ideal.Quotient.mk (coordIdeal k n s) (1 : R k n) = 0 := by simpa using e.symm
  have ht := (Ideal.Quotient.eq_zero_iff_mem).1 hz
  exact coordIdeal_proper k n s (Ideal.eq_top_of_isUnit_mem _ ht isUnit_one)

theorem fresh_iff (j : Fin n) :
    Function.Injective (fun b : R k n ⧸ coordIdeal k n s =>
      Ideal.Quotient.mk (coordIdeal k n s) (coord k n j) * b) ↔ j ∉ s :=
  ⟨fun h hj => repeated_not_regular k n s j hj h, quotient_mul_injective k n s j⟩

section RegularSequence
open RingTheory.Sequence

theorem ofList_coords (l : List (Fin n)) :
    Ideal.ofList (l.map (coord k n)) = coordIdeal k n l.toFinset := by
  unfold Ideal.ofList coordIdeal
  congr 1
  ext x
  simp [List.mem_toFinset]

theorem coord_smul_top (s : Finset (Fin n)) :
    coordIdeal k n s • (⊤ : Submodule (R k n) (R k n)) = coordIdeal k n s := by
  change coordIdeal k n s • (⊤ : Ideal (R k n)) = coordIdeal k n s
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem no_repeat_take (l : List (Fin n)) (hl : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l[i] ∉ (l.take i).toFinset := by
  intro h
  rw [List.mem_toFinset, List.mem_iff_getElem] at h
  obtain ⟨j,hj,e⟩ := h
  have hj' : j < l.length := by rw [List.length_take] at hj; omega
  rw [List.getElem_take] at e
  have eq := hl.getElem_inj_iff.mp e
  rw [List.length_take] at hj
  omega

/-- Every list of distinct Laurent coordinates is a regular sequence in the
actual pinned Mathlib sense, independently of the ordering. -/
theorem coordinate_sequence_regular (l : List (Fin n)) (hl : l.Nodup) :
    IsRegular (R k n) (l.map (coord k n)) where
  regular_mod_prev i hi := by
    have hi' : i < l.length := by simpa using hi
    rw [← List.map_take, ofList_coords, coord_smul_top, List.getElem_map]
    change IsSMulRegular (R k n ⧸ coordIdeal k n (l.take i).toFinset) (coord k n l[i])
    exact quotient_mul_injective k n _ _ (no_repeat_take n l hl i hi')
  top_ne_smul := by
    rw [ofList_coords, coord_smul_top]
    exact Ne.symm (coordIdeal_proper k n l.toFinset)

/-- If a list repeats a coordinate, the actual regular sequence predicate fails. -/
theorem coordinate_sequence_iff (l : List (Fin n)) :
    IsRegular (R k n) (l.map (coord k n)) ↔ l.Nodup := by
  constructor
  · intro hr
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj e
    have hi : i < l.length := lt_trans hij hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some_inj] at e
    have hreg := hr.regular_mod_prev j (by simpa using hj)
    rw [← List.map_take, ofList_coords, coord_smul_top, List.getElem_map] at hreg
    change IsSMulRegular (R k n ⧸ coordIdeal k n (l.take j).toFinset) (coord k n l[j]) at hreg
    apply repeated_not_regular k n (l.take j).toFinset l[j] _ hreg
    rw [List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨i, by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take]
    exact e
  · exact coordinate_sequence_regular k n l

theorem rank_three_regular :
    IsRegular (R ℚ 3) (([2,0,1] : List (Fin 3)).map (coord ℚ 3)) :=
  coordinate_sequence_regular ℚ 3 _ (by decide)

theorem repeated_rank_three :
    ¬ IsRegular (R ℚ 3) (([0,2,0] : List (Fin 3)).map (coord ℚ 3)) := by
  rw [coordinate_sequence_iff]
  decide

theorem rank_three_projection :
    Ideal.Quotient.mk (coordIdeal ℚ 3 {0,2}) (coord ℚ 3 0) = 0 ∧
    Ideal.Quotient.mk (coordIdeal ℚ 3 {0,2}) (coord ℚ 3 2) = 0 ∧
    Ideal.Quotient.mk (coordIdeal ℚ 3 {0,2}) (coord ℚ 3 1) ≠ 0 ∧
    IsSMulRegular (R ℚ 3 ⧸ coordIdeal ℚ 3 {0,2}) (coord ℚ 3 1) := by
  refine ⟨(quotient_coord_zero_iff ℚ 3 _ _).2 (by decide),
    (quotient_coord_zero_iff ℚ 3 _ _).2 (by decide), ?_, ?_⟩
  · rw [ne_eq, quotient_coord_zero_iff]; decide
  · exact quotient_mul_injective ℚ 3 _ _ (by decide)

end RegularSequence

end
end GLCTorusRegularCoordinates
