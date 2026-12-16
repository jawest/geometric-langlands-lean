import GLCSpectralEven

/-!
# A resolution of the countable sum

Take the direct sum of the even shifts of P. Both strict representatives
and degree −1 homotopies can be assembled on finite-support inputs.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

variable (K : Type u) [Field K]

def familyPiece (j : ℤ) : Submodule K (ℕ →₀ P K) where
  carrier := {x | ∀ n : ℕ, x n ∈ piece K (j+2*n)}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hx hy n => Submodule.add_mem _ (hx n) (hy n)
  smul_mem' := fun r _ hx n => Submodule.smul_mem _ r (hx n)

abbrev familyP : DG K where
  V := ℕ →₀ P K
  M := {
    gr := familyPiece K
    diff := Finsupp.mapRange.linearMap (d K)
    act := Finsupp.mapRange.linearMap (resolved K).M.act
    up := fun j _ hx n => by rw [add_right_comm]; exact d_degree K (hx n)
    down := fun j _ hx n => by
      rw [show j-1+2*(n : ℤ) = j+2*n-1 by omega]
      exact (resolved K).M.down _ _ (hx n)
    dd := fun x => Finsupp.ext (fun n => square_zero K (x n))
    aa := fun x => Finsupp.ext (fun n => (resolved K).M.aa (x n))
    da := fun x => Finsupp.ext (fun n => (resolved K).M.da (x n)) }
  generate := by
    intro R hz ha hg x
    induction x using Finsupp.induction_linear with
    | zero => exact hz
    | add x y hx hy => exact ha _ _ hx hy
    | single n a =>
      refine (shiftedP K n).generate (fun t => R (Finsupp.single n t))
        (by simpa) (fun x y u v => by simpa [Finsupp.single_add] using ha _ _ u v) ?_ a
      intro j t ht
      apply hg j
      intro m
      by_cases h : n = m
      · subst m; rw [Finsupp.single_eq_same]; exact ht
      · rw [Finsupp.single_apply, if_neg h]; exact Submodule.zero_mem _
  separate := by
    intro j x hx h
    apply Finsupp.ext
    exact fun n => (shiftedP K n).separate j _ (hx n) (fun l hl =>
      h (l.comp (Finsupp.lapply n)) (fun i hi y hy => hl i hi _ (hy n)))

def familyIn (n : ℕ) : shiftedP K n ⟶ familyP K :=
  ⟨Finsupp.lsingle n, by
    refine ⟨?_, ?_, ?_⟩
    · intro j x hx m
      rw [Finsupp.lsingle_apply, Finsupp.single_apply]
      split
      · next h => subst m; exact hx
      · exact Submodule.zero_mem _
    · intro x
      apply Finsupp.ext
      intro m
      change Finsupp.single n ((resolved K).M.act x) m = (resolved K).M.act (Finsupp.single n x m)
      simp [Finsupp.single_apply, apply_ite ((resolved K).M.act : P K → P K)]
    · intro x
      apply Finsupp.ext
      intro m
      change Finsupp.single n (d K x) m = d K (Finsupp.single n x m)
      simp [Finsupp.single_apply, apply_ite (d K : P K → P K)]⟩

def familyAug : familyP K ⟶ points K :=
  ⟨Finsupp.mapRange.linearMap (proj K),
    fun _ _ hx n hn => (projection K).2.2 _ hn _ (hx n),
    fun x => Finsupp.ext (fun n => (augmentation K).property.2.1 (x n)),
    fun x => Finsupp.ext (fun n => (projection K).2.1 (x n))⟩

def pointIn (n : ℕ) : point K n ⟶ points K := ⟨inj K n, inj_dg n⟩

theorem family_square (n : ℕ) :
    familyIn K n ≫ familyAug K = shiftedAug K n ≫ pointIn K n := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro m
  change proj K (Finsupp.single n x m) = Finsupp.single n (proj K x) m
  simp [Finsupp.single_apply, apply_ite (proj K : P K → K)]

theorem family_qis : qis K (familyAug K) := by
  constructor
  · intro j y hy _
    let s : K →ₗ[K] P K := (LinearMap.id : K →ₗ[K] K).smulRight (gen K 0)
    refine ⟨Finsupp.mapRange.linearMap s y, ?_, ?_, 0, Submodule.zero_mem _, ?_⟩
    · intro n
      change y n • gen K 0 ∈ piece K (j+2*n)
      by_cases h : j+2*(n : ℤ) = 0
      · rw [h]
        exact Submodule.smul_mem _ _ (by simpa using gen_degree K 0)
      · rw [hy n h, zero_smul]
        exact Submodule.zero_mem _
    · apply Finsupp.ext
      intro n
      change d K (y n • gen K 0) = 0
      rw [map_smul, (d_gen K).1, smul_zero]
    · rw [map_zero, zero_add]
      apply Finsupp.ext
      intro n
      change proj K (y n • gen K 0) = y n
      simp [proj, coeff_gen]
  · rintro j x hx hd ⟨y,_,he⟩
    refine ⟨Finsupp.mapRange.linearMap (contract K) x, fun n => ?_, ?_⟩
    · rw [show j-1+2*(n : ℤ) = j+2*n-1 by omega]
      exact contract_degree K (hx n)
    · apply Finsupp.ext
      intro n
      have hz : proj K (x n) = 0 := DFunLike.congr_fun he.symm n
      have hdx : d K (x n) = 0 := DFunLike.congr_fun hd n
      change d K (contract K (x n)) = x n
      simpa [hz, hdx] using contraction K (x n)

def familyDesc (f : ∀ n, shiftedP k n ⟶ X) : familyP k ⟶ X :=
  ⟨Finsupp.lsum (R := k) (M := P k) (N := X.V) k (fun n => (f n).val), by
    refine ⟨?_, ?_, ?_⟩
    · intro j x hx
      rw [Finsupp.lsum_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun n _ => (f n).property.1 j _ (hx n)
    · intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single n a =>
        change Finsupp.lsum (R := k) (M := P k) (N := X.V) k (fun n => (f n).val) ((familyP k).M.act ((familyIn k n).val a)) = _
        rw [← (familyIn k n).property.2.1]
        change Finsupp.lsum (R := k) (M := P k) (N := X.V) k (fun n => (f n).val) (Finsupp.single n ((shiftedP k n).M.act a)) = _
        rw [Finsupp.lsum_single, Finsupp.lsum_single, (f n).property.2.1]
    · intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single n a =>
        change Finsupp.lsum (R := k) (M := P k) (N := X.V) k (fun n => (f n).val) ((familyP k).M.diff ((familyIn k n).val a)) = _
        rw [← (familyIn k n).property.2.2]
        change Finsupp.lsum (R := k) (M := P k) (N := X.V) k (fun n => (f n).val) (Finsupp.single n ((shiftedP k n).M.diff a)) = _
        rw [Finsupp.lsum_single, Finsupp.lsum_single, (f n).property.2.2]⟩

theorem family_fac (f : ∀ n, shiftedP k n ⟶ X) (n : ℕ) :
    familyIn k n ≫ familyDesc f = f n := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact Finsupp.lsum_single k (fun i => (f i).val) n x

theorem family_ht (f g : familyP k ⟶ X)
    (e : ∀ n, DGht (familyIn k n ≫ f) (familyIn k n ≫ g)) : DGht f g := by
  unfold DGht at e
  choose t ht ha hd using e
  let T := Finsupp.lsum (R := k) (M := P k) (N := X.V) k t
  have eq (n : ℕ) (x : P k) : T ((familyIn k n).val x) = t n x :=
    Finsupp.lsum_single k t n x
  refine ⟨T, ?_, ?_, ?_⟩
  · intro j x hx
    rw [show T = Finsupp.lsum (R := k) (M := P k) (N := X.V) k t from rfl, Finsupp.lsum_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun n _ => ht n j _ (hx n)
  · intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single n x =>
      change T ((familyP k).M.act ((familyIn k n).val x)) = -X.M.act (T ((familyIn k n).val x))
      rw [← (familyIn k n).property.2.1, eq, eq, ha]
  · intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy]
      abel
    | single n x =>
      change X.M.diff (T ((familyIn k n).val x)) +
        T ((familyP k).M.diff ((familyIn k n).val x)) = _
      rw [← (familyIn k n).property.2.2, eq, eq]
      exact hd n x

theorem family_lifts : lifts (familyP K) := by
  intro A B w hw f
  choose g hg using fun n => shifted_lifts K n w hw (familyIn K n ≫ f)
  refine ⟨familyDesc g, family_ht _ _ (fun n => ?_)⟩
  rw [← Category.assoc, family_fac]
  exact hg n

end
end GLCSpectral
