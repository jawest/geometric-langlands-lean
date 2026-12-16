import GLCOperatorSections
import GLCLaurentInversion

/-!
# Changing coordinates on bounded operators

The commutator filtration is intrinsic. A change of coordinates is
semilinear in the left coefficient and commutes with restriction whenever
the corresponding square of function rings commutes.
-/

open CategoryTheory GLCPrincipal
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

variable (k : Type u) [Field k]
section
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (e : R ≃ₐ[k] S)

def conjugation : Op k R ≃ₐ[k] Op k S := e.toLinearEquiv.algConj k

theorem conjugation_apply (F : Op k R) (p : S) :
    conjugation k e F p = e (F (e.symm p)) := rfl

theorem conjugation_mult (p : R) :
    conjugation k e (mult k R p) = mult k S (e p) := by
  refine LinearMap.ext fun q => ?_
  rw [conjugation_apply, mult_apply, map_mul, AlgEquiv.apply_symm_apply, mult_apply]

theorem comm_conjugation (p : S) (F : Op k R) :
    comm k S p (conjugation k e F) = conjugation k e (comm k R (e.symm p) F) := by
  rw [comm_apply, comm_apply, map_sub, map_mul, map_mul, conjugation_mult,
    AlgEquiv.apply_symm_apply]

theorem conjugation_order {n : ℕ} {F : Op k R} (h : F ∈ orderLe k R n) :
    conjugation k e F ∈ orderLe k S n := by
  induction n generalizing F with
  | zero =>
    apply (order_zero k _ _).mpr
    intro p
    rw [comm_conjugation, (order_zero k _ _).mp h, map_zero]
  | succ n ih =>
    apply (order_succ k _ _ _).mpr
    intro p
    rw [comm_conjugation]
    exact ih ((order_succ k _ _ _).mp h _)

def boundedChange (n : ℕ) : orderLe k R n ≃ₗ[k] orderLe k S n where
  toFun F := ⟨_,conjugation_order k e F.property⟩
  invFun F := ⟨_,conjugation_order k e.symm F.property⟩
  left_inv F := Subtype.ext ((conjugation k e).symm_apply_apply F.val)
  right_inv F := Subtype.ext ((conjugation k e).apply_symm_apply F.val)
  map_add' F G := Subtype.ext (map_add (conjugation k e) F.val G.val)
  map_smul' c F := Subtype.ext (map_smul (conjugation k e).toLinearEquiv c F.val)
end

variable [CharZero k] {U V : Domain k} (e : Functions k U ≃ₐ[k] Functions k V)

def transport (n : ℕ) : Sections k U n ≃ₗ[k] Sections k V n :=
  (operator k U n).trans ((boundedChange k e n).trans (operator k V n).symm)

theorem operator_transport {n : ℕ} (s : Sections k U n) :
    (operator k V n (transport k e n s)).val = conjugation k e (operator k U n s).val := by
  simp only [transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem transport_apply {n : ℕ} (s : Sections k U n) (p : Functions k U) :
    (operator k V n (transport k e n s)).val (e p) = e ((operator k U n s).val p) := by
  rw [operator_transport, conjugation_apply, AlgEquiv.symm_apply_apply]

theorem transport_smul {n : ℕ} (s : Sections k U n) (a : Functions k U) :
    transport k e n (a • s) = e a • transport k e n s := by
  apply (operator k V n).injective
  apply Subtype.ext
  rw [operator_transport, operator_smul, map_mul, conjugation_mult, operator_smul,
    operator_transport]

theorem transport_raise {i j : ℕ} (h : i ≤ j) (s : Sections k U i) :
    transport k e j (raise k U h s) = raise k V h (transport k e i s) := by
  apply (operator k V j).injective
  apply Subtype.ext
  rw [operator_transport, operator_raise, operator_raise, operator_transport]

theorem transport_compose {i j : ℕ} (s : Sections k U i) (t : Sections k U j) :
    transport k e (i+j) (compose k U s t) =
      compose k V (transport k e i s) (transport k e j t) := by
  apply section_ext
  intro p
  obtain ⟨p,rfl⟩ := e.surjective p
  rw [transport_apply, compose_apply, compose_apply, transport_apply, transport_apply]

theorem transport_res {U' V' : Domain k} (e' : Functions k U' ≃ₐ[k] Functions k V')
    (i : U' ⟶ U) (j : V' ⟶ V)
    (h : ∀ a, res k _ _ j (e a) = e' (res k _ _ i a)) {n : ℕ} (s : Sections k U n) :
    sectionRes k _ _ j (transport k e n s) = transport k e' n (sectionRes k _ _ i s) := by
  apply (operator k V' n).injective
  apply Subtype.ext
  suffices ∀ p, (operator k V' n (sectionRes k _ _ j (transport k e n s))).val
      (algebraMap (Polynomial k) (Functions k V') p) =
      (operator k V' n (transport k e' n (sectionRes k _ _ i s))).val
      (algebraMap (Polynomial k) (Functions k V') p) from
    congrArg (fun F : finiteOrder k (Functions k V') => F.val) (finite_ext k _ (equation k V')
      (forgetBound k _ (operator k V' n (sectionRes k _ _ j (transport k e n s))))
      (forgetBound k _ (operator k V' n (transport k e' n (sectionRes k _ _ i s)))) this)
  intro p
  obtain ⟨q,hq⟩ := e.surjective (algebraMap (Polynomial k) (Functions k V) p)
  rw [← (res k _ _ j).commutes p, ← hq, operator_res_apply, transport_apply, h, h,
    transport_apply, operator_res_apply]

end
end GLCOperatorSheaf
