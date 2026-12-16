import GLCPrincipalOrder

/-!
# Extension between principal opens of the affine line

Bounded operators are spanned by localized coefficients times derivative
powers. This gives extension along any polynomial-algebra map between
two principal localizations, preserving each bound.
-/

namespace GLCPrincipal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]
  [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
  (g : Polynomial k) [IsLocalization.Away g R]
local notation "ι" => algebraMap (Polynomial k) R

def term (j : ℕ) (p : R) : Op k R := mult k R p * (deriv k R g).toLinearMap ^ j

theorem term_zero (p : R) : term k R g 0 p = mult k R p := by rw [term, pow_zero, mul_one]

theorem term_order (j : ℕ) (p : R) : term k R g j p ∈ orderLe k R j := by
  induction j with
  | zero => rw [term_zero]; exact mult_order_zero k R p
  | succ j ih =>
    rw [term, pow_succ, ← mul_assoc]
    exact order_mul k R ih (order_deriv k R g)

theorem comm_term (j : ℕ) (p : R) :
    comm k R (ι Polynomial.X) (term k R g (j+1) p) = (j+1) • term k R g j p := by
  have e (i : ℕ) : term k R g (i+1) p = term k R g i p * (deriv k R g).toLinearMap := by
    rw [term, term, pow_succ, mul_assoc]
  induction j with
  | zero =>
    rw [e, comm_mul, (order_zero k R _).mp (term_order k R g 0 p), comm_X,
      zero_mul, zero_add, mul_one, zero_add, one_smul]
  | succ j ih =>
    rw [e (j+1), comm_mul, ih, comm_X, mul_one, smul_mul_assoc, ← e, succ_nsmul _ (j+1)]

def ordered (n : ℕ) : Submodule k (Op k R) :=
  Submodule.span k {F | ∃ j ≤ n, ∃ p, term k R g j p = F}

theorem term_mem {j n : ℕ} (hj : j ≤ n) (p : R) :
    term k R g j p ∈ ordered k R g n :=
  Submodule.subset_span ⟨j, hj, p, rfl⟩

variable [CharZero k]

private theorem primitive {n : ℕ} {F : Op k R} (h : F ∈ ordered k R g n) :
    ∃ G ∈ ordered k R g (n+1), comm k R (ι Polynomial.X) G = F := by
  unfold ordered at h
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, (ordered k R g _).zero_mem, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs,rfl⟩ := hx
    obtain ⟨t,ht,rfl⟩ := hy
    exact ⟨s+t, (ordered k R g _).add_mem hs ht, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨s,hs,rfl⟩ := hx
    exact ⟨c • s, (ordered k R g _).smul_mem _ hs, map_smul _ _ _⟩
  | mem F hF =>
    obtain ⟨j,hj,p,rfl⟩ := hF
    have hn : ((j+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine ⟨((j+1 : ℕ) : k)⁻¹ • term k R g (j+1) p,
      (ordered k R g _).smul_mem _ (term_mem k R g (Nat.succ_le_succ hj) p), ?_⟩
    rw [map_smul, comm_term, ← Nat.cast_smul_eq_nsmul k (j+1),
      smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem order_eq_ordered (n : ℕ) : orderLe k R n = ordered k R g n := by
  apply le_antisymm
  · intro F h
    have hz (i : ℕ) (A : Op k R) (e : comm k R (ι Polynomial.X) A = 0) :
        A ∈ ordered k R g i := by
      rw [centralizer k R g A e, ← term_zero k R g]
      exact term_mem k R g (Nat.zero_le _) _
    induction n generalizing F with
    | zero => exact hz _ F ((order_zero k R F).mp h _)
    | succ n ih =>
      obtain ⟨G,hG,e⟩ := primitive k R g (ih ((order_succ k R n F).mp h (ι Polynomial.X)))
      have hd : comm k R (ι Polynomial.X) (F - G) = 0 := by rw [map_sub, e, sub_self]
      simpa only [sub_add_cancel] using (ordered k R g _).add_mem (hz _ _ hd) hG
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,p,rfl⟩
    exact order_mono k R hj (term_order k R g j p)

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] (h : Polynomial k) [IsLocalization.Away h S]
  (f : R →ₐ[Polynomial k] S)

omit [CharZero k] in
/-- Differentiation commutes with further restriction, including on fractions. -/
theorem deriv_map (x : R) : deriv k S h (f x) = f (deriv k R g x) := by
  obtain ⟨n,p,e⟩ := IsLocalization.Away.surj g x
  rw [← map_pow] at e
  have a := congrArg (deriv k S h) (congrArg f e)
  have b := congrArg f (congrArg (deriv k R g) e)
  simp only [map_mul, AlgHom.commutes, Derivation.leibniz, deriv_polynomial,
    smul_eq_mul, map_add] at a b
  have hu := IsUnit.map f (IsLocalization.Away.algebraMap_pow_isUnit g n (S := R))
  rw [← map_pow, AlgHom.commutes] at hu
  exact hu.mul_right_inj.mp (add_left_cancel (a.trans b.symm))

omit [CharZero k] in
theorem term_map (j : ℕ) (p x : R) :
    term k S h j (f p) (f x) = f (term k R g j p x) := by
  induction j generalizing x with
  | zero => rw [term_zero, term_zero, mult_apply, mult_apply, map_mul]
  | succ j ih =>
    have step (A : Type u) [CommRing A] [Algebra k A] (d : Op k A) (m : Op k A) :
        m * d ^ (j+1) = (m * d^j) * d := by rw [pow_succ, mul_assoc]
    rw [term, term, step, step R]
    change term k S h j (f p) (deriv k S h (f x)) = f (term k R g j p (deriv k R g x))
    rw [deriv_map k R g S h f]
    exact ih _

include g h in
theorem extend_bound {n : ℕ} {F : Op k R} (hF : F ∈ orderLe k R n) :
    ∃ G ∈ orderLe k S n, ∀ x : R, G (f x) = f (F x) := by
  rw [order_eq_ordered k R g, ordered] at hF
  induction hF using Submodule.span_induction with
  | zero => exact ⟨0, (orderLe k S n).zero_mem, fun x => (map_zero f).symm⟩
  | add A B _ _ ha hb =>
    obtain ⟨C,hc,ec⟩ := ha
    obtain ⟨D,hd,ed⟩ := hb
    exact ⟨C+D, (orderLe k S n).add_mem hc hd, fun x => by
      rw [LinearMap.add_apply, LinearMap.add_apply, ec, ed, map_add]⟩
  | smul c A _ ha =>
    obtain ⟨C,hc,ec⟩ := ha
    refine ⟨c • C, (orderLe k S n).smul_mem c hc, fun x => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ec]
    exact (map_smul (f.restrictScalars k) c (A x)).symm
  | mem F hF =>
    obtain ⟨j,hj,p,rfl⟩ := hF
    exact ⟨_, order_mono k S hj (term_order k S h j (f p)), term_map k R g S h f j p⟩

include g h in
private theorem exists_extension (F : finiteOrder k R) :
    ∃ G : finiteOrder k S, ∀ x : R, G.val (f x) = f (F.val x) := by
  obtain ⟨n,hn⟩ := F.property
  obtain ⟨G,hG,e⟩ := extend_bound k R g S h f hn
  exact ⟨⟨G,n,hG⟩,e⟩

private def liftOp (F : finiteOrder k R) : finiteOrder k S :=
  (exists_extension k R g S h f F).choose

private theorem liftOp_apply (F : finiteOrder k R) (x : R) :
    (liftOp k R g S h f F).val (f x) = f (F.val x) :=
  (exists_extension k R g S h f F).choose_spec x

/-- Restriction along a polynomial-algebra map between two localizations.
The map on operators respects composition because it intertwines evaluation. -/
def transition : finiteOrder k R →ₐ[k] finiteOrder k S where
  toFun := liftOp k R g S h f
  map_one' := by
    apply finite_ext k S h
    intro p
    rw [← f.commutes p, liftOp_apply]
    rfl
  map_zero' := by
    apply finite_ext k S h
    intro p
    rw [← f.commutes p, liftOp_apply]
    exact map_zero f
  map_add' A B := by
    apply finite_ext k S h
    intro p
    rw [← f.commutes p, liftOp_apply]
    change f (A.val (ι p) + B.val (ι p)) =
      (liftOp k R g S h f A).val (f (ι p)) + (liftOp k R g S h f B).val (f (ι p))
    rw [liftOp_apply, liftOp_apply, map_add]
  map_mul' A B := by
    apply finite_ext k S h
    intro p
    rw [← f.commutes p, liftOp_apply]
    change f (A.val (B.val (ι p))) =
      (liftOp k R g S h f A).val ((liftOp k R g S h f B).val (f (ι p)))
    rw [liftOp_apply, liftOp_apply]
  commutes' c := by
    apply finite_ext k S h
    intro p
    rw [← f.commutes p, liftOp_apply]
    exact map_smul (f.restrictScalars k) c (ι p)

theorem transition_apply (F : finiteOrder k R) (x : R) :
    (transition k R g S h f F).val (f x) = f (F.val x) :=
  liftOp_apply k R g S h f F x

theorem transition_unique (F : finiteOrder k R) (G : finiteOrder k S)
    (e : ∀ x, G.val (f x) = f (F.val x)) : G = transition k R g S h f F := by
  apply finite_ext k S h
  intro p
  rw [← f.commutes p, e, transition_apply]

theorem transition_order {F : finiteOrder k R} {n : ℕ} (hn : F.val ∈ orderLe k R n) :
    (transition k R g S h f F).val ∈ orderLe k S n := by
  obtain ⟨G,hG,e⟩ := extend_bound k R g S h f hn
  rw [← transition_unique k R g S h f F ⟨G,n,hG⟩ e]
  exact hG

omit [CharZero k] [IsScalarTower k (Polynomial k) S] [IsScalarTower k (Polynomial k) R] in
private theorem reflect_bound (hf : Function.Injective f)
    (n : ℕ) (A : Op k R) (B : Op k S) (e : ∀ x, B (f x) = f (A x))
    (hb : B ∈ orderLe k S n) : A ∈ orderLe k R n := by
  have hc (U : Op k R) (V : Op k S) (d : ∀ x, V (f x) = f (U x)) (p x : R) :
      comm k S (f p) V (f x) = f (comm k R p U x) := by
    simp only [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, mult_apply]
    rw [← map_mul, d, d x, map_sub, map_mul f p (U x)]
  induction n generalizing A B with
  | zero =>
    apply (order_zero k R _).mpr
    intro p
    refine LinearMap.ext fun x => hf ?_
    rw [← hc A B e, (order_zero k S _).mp hb, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | succ n ih =>
    apply (order_succ k R _ _).mpr
    intro p
    exact ih _ _ (hc A B e p) ((order_succ k S _ _).mp hb _)

omit [CharZero k] [Algebra k R] [Algebra k S] in
include g h in
theorem map_injective (hh : h ≠ 0) : Function.Injective f := by
  have hs : Function.Injective (algebraMap (Polynomial k) S) := by
    intro x y e
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq h e
    exact mul_left_cancel₀ (pow_ne_zero n hh) hn
  intro x y e
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj g (x-y)
  have hz : f (x-y) = 0 := by rw [map_sub, e, sub_self]
  have he := congrArg f hp
  rw [map_mul, hz, zero_mul, AlgHom.commutes, ← map_zero (algebraMap (Polynomial k) S)] at he
  have hp0 := hs he
  rw [← hp0, map_zero] at hp
  apply sub_eq_zero.mp
  exact (IsLocalization.Away.algebraMap_pow_isUnit g n (S := R)).mul_left_inj.mp
    (hp.trans (zero_mul _).symm)

theorem transition_order_iff (hh : h ≠ 0) (F : finiteOrder k R) (n : ℕ) :
    (transition k R g S h f F).val ∈ orderLe k S n ↔ F.val ∈ orderLe k R n :=
  ⟨reflect_bound k R S f (map_injective k R g S h f hh) n _ _
    (transition_apply k R g S h f F), transition_order k R g S h f⟩

theorem transition_injective (hh : h ≠ 0) : Function.Injective (transition k R g S h f) := by
  intro F G e
  apply Subtype.ext
  refine LinearMap.ext fun x => map_injective k R g S h f hh ?_
  rw [← transition_apply k R g S h f, ← transition_apply k R g S h f G, e]

theorem transition_id (F : finiteOrder k R) :
    transition k R g R g (AlgHom.id _ _) F = F :=
  (transition_unique k R g R g _ F F (fun _ => rfl)).symm

theorem transition_comp (U : Type u) [CommRing U] [Algebra k U] [Algebra (Polynomial k) U]
    [IsScalarTower k (Polynomial k) U] (l : Polynomial k) [IsLocalization.Away l U]
    (j : S →ₐ[Polynomial k] U) (F : finiteOrder k R) :
    transition k S h U l j (transition k R g S h f F) =
      transition k R g U l (j.comp f) F := by
  apply transition_unique
  intro x
  rw [AlgHom.comp_apply, transition_apply, transition_apply, AlgHom.comp_apply]

end
end GLCPrincipal
