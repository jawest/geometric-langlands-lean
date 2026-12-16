import GLCAffineCartierUnit

/-!
# The natural horizontal reconstruction map

Multiplication from the scalar extension of the horizontals is onto by
the finite Taylor decomposition. Its kernel has no horizontal vectors by
the unit comparison. Nilpotence then forces the kernel to be zero.
-/

open CategoryTheory Polynomial TensorProduct GLCAffineTaylor
namespace GLCAffineCartier
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "S₀" => scalars k p

omit [NeZero p] in
/-- A horizontal map is injective if it kills no nonzero horizontal vector. -/
theorem injective_of_horizontal {P Q : Differential k p} (f : HorizontalHom P Q)
    (h : ∀ x : invariant P, f.hom x.val = 0 → x.val = 0) :
    Function.Injective f.hom := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  suffices ∀ i : ℕ, P.conn.op^[i] x = 0 → x = 0 from this p (P.nil x)
  intro i hi
  induction i with
  | zero => exact hi
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hi
    apply ih
    apply h ⟨P.conn.op^[i] x, hi⟩
    change f.hom (P.conn.op^[i] x) = 0
    rw [f.comm.iterate_right i x, hx]
    exact (Module.End.pow_apply Q.conn.op i 0).symm.trans (map_zero _)

variable (P : Differential k p)

abbrev base := ModuleCat.of S₀ (invariant P)

def multiply : (k[X] ⊗[S₀] base P) →ₗ[k[X]] P.carrier :=
  LinearMap.liftBaseChange k[X] (invariant P).subtype

omit [NeZero p] in
theorem multiply_tmul (a : k[X]) (x : invariant P) :
    multiply P (a ⊗ₜ[S₀] x) = a • x.val :=
  LinearMap.liftBaseChange_tmul _ _ _ _

def counitMap : HorizontalHom (extendObj (base P)) P where
  hom := multiply P
  comm := by
    intro x
    change multiply P ((canonical (base P)).op x) = P.conn.op (multiply P x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      rw [canonical_tmul, multiply_tmul, multiply_tmul, P.conn.leibniz,
        derivative'_apply, (mem_horizontals p P.conn _).mp m.property, smul_zero, add_zero]

theorem multiply_injective : Function.Injective (multiply P) := by
  apply injective_of_horizontal (counitMap P)
  intro x
  obtain ⟨m, rfl⟩ := (baseEquiv (base P)).surjective x
  change multiply P (1 ⊗ₜ[S₀] m) = 0 → (1 : k[X]) ⊗ₜ[S₀] m = 0
  rw [multiply_tmul, one_smul]
  intro h
  have he : m = 0 := Subtype.ext h
  rw [he, tmul_zero]

theorem multiply_surjective : Function.Surjective (multiply P) := by
  intro x
  obtain ⟨h, rfl⟩ := (decomposition p P.conn P.nil).surjective x
  refine ⟨∑ i : Fin p, ((X : k[X]) ^ i.val) ⊗ₜ[S₀] h i, ?_⟩
  rw [map_sum, decomposition_apply]
  exact Finset.sum_congr rfl (fun i _ => multiply_tmul P _ _)

def recover : (k[X] ⊗[S₀] base P) ≃ₗ[k[X]] P.carrier :=
  LinearEquiv.ofBijective (multiply P) ⟨multiply_injective P, multiply_surjective P⟩

theorem recover_tmul (a : k[X]) (x : invariant P) :
    recover P (a ⊗ₜ[S₀] x) = a • x.val := multiply_tmul P a x

theorem recover_horizontal (x : k[X] ⊗[S₀] base P) :
    recover P ((canonical (base P)).op x) = P.conn.op (recover P x) :=
  (counitMap P).comm x

def counitAt : extendObj (base P) ≅ P where
  hom := counitMap P
  inv := ⟨(recover P).symm.toLinearMap, by
    intro x
    change (recover P).symm (P.conn.op x) = (canonical (base P)).op ((recover P).symm x)
    apply (recover P).injective
    rw [recover_horizontal, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  hom_inv_id := HorizontalHom.ext (LinearMap.ext fun x => (recover P).symm_apply_apply x)
  inv_hom_id := HorizontalHom.ext (LinearMap.ext fun x => (recover P).apply_symm_apply x)

variable {P} {Q : Differential k p}

theorem recover_natural (f : HorizontalHom P Q) (x : k[X] ⊗[S₀] base P) :
    recover Q (AlgebraTensorModule.lTensor k[X] k[X] (invariantMap f) x) =
      f.hom (recover P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [AlgebraTensorModule.lTensor_tmul, recover_tmul, recover_tmul, map_smul]
    rfl

variable (k p)

def counitIso : fixed k p ⋙ extend k p ≅ 𝟭 (Differential k p) :=
  NatIso.ofComponents (fun P => counitAt P) (by
    intro P Q f
    exact HorizontalHom.ext (LinearMap.ext (recover_natural f)))

end
end GLCAffineCartier
