import GLCSpectralPolynomialDG

/-! # Product Hom out of the exterior resolution in all integer degrees -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

abbrev Seq (M : DG k) := ℕ → M.V

def rows (M : DG k) (i : ℤ) : Submodule k (Seq M) :=
  Submodule.pi Set.univ (fun n : ℕ => M.M.gr (-2*n+i))

theorem row_iff {x : Seq M} : x ∈ rows M i ↔ ∀ n : ℕ, x n ∈ M.M.gr (-2*n+i) :=
  ⟨fun h n => h n trivial, fun h n _ => h n⟩

def advance (M : DG k) : Module.End k (Seq M) where
  toFun x := fun | 0 => 0 | n+1 => x n
  map_add' := by intros; funext n; cases n <;> simp
  map_smul' := by intros; funext n; cases n <;> simp

theorem advance_zero (x : Seq M) : advance M x 0 = 0 := rfl
theorem advance_succ (x : Seq M) (n : ℕ) : advance M x (n+1) = x n := rfl

def boundary (M : DG k) : Module.End k (Seq M) where
  toFun x n := M.M.diff (x n) - M.M.act (advance M x n)
  map_add' := by intros; funext; simp; abel
  map_smul' := by intros; funext; simp [smul_sub]

theorem boundary_apply (x : Seq M) (n : ℕ) :
    boundary M x n = M.M.diff (x n) - M.M.act (advance M x n) := rfl

theorem boundary_zero (x : Seq M) : boundary M x 0 = M.M.diff (x 0) := by
  rw [boundary_apply, advance_zero, map_zero, sub_zero]

theorem boundary_succ (x : Seq M) (n : ℕ) :
    boundary M x (n+1) = M.M.diff (x (n+1)) - M.M.act (x n) := rfl

def hom (M : DG k) : Data k (Seq M) where
  gr := rows M
  δ := boundary M
  T := advance M
  up := by
    intro j x hx
    have h := row_iff.mp hx
    apply row_iff.mpr
    rintro (_|n)
    · rw [boundary_zero, ← add_assoc]
      exact M.M.up _ _ (h 0)
    · rw [boundary_succ]
      apply Submodule.sub_mem
      · rw [← add_assoc]; exact M.M.up _ _ (h _)
      · rw [show -2*((n+1 : ℕ) : ℤ)+(j+1) = -2*n+j-1 by omega]
        exact M.M.down _ _ (h _)
  two := by
    intro j x hx
    apply row_iff.mpr
    rintro (_|n)
    · exact Submodule.zero_mem _
    · rw [show -2*((n+1 : ℕ) : ℤ)+(j+2) = -2*n+j by omega]
      exact row_iff.mp hx n
  sq x := by
    funext n
    cases n with
    | zero => simp [boundary_zero, M.M.dd]
    | succ n =>
      rw [boundary_succ, boundary_succ, boundary_apply x n]
      simp [M.M.da, M.M.dd, M.M.aa]
  commute x := by
    funext n
    cases n <;> simp [boundary_zero, boundary_succ, advance_zero, advance_succ, boundary_apply]

def signedPiece (M : DG k) (i : ℤ) : Submodule k (P k →ₗ[k] M.V) where
  carrier := {f | signed M.M i f}
  zero_mem' := by simp [signed]
  add_mem' hf hg := ⟨fun j x hx => Submodule.add_mem _ (hf.1 j x hx) (hg.1 j x hx),
    fun x => by simp [hf.2, hg.2, smul_add]⟩
  smul_mem' a _ hf := ⟨fun j x hx => Submodule.smul_mem _ a (hf.1 j x hx),
    fun x => by simp [hf.2, smul_comm a (sign k i)]⟩

def values (f : P k →ₗ[k] M.V) : Seq M := fun n => f (gen k n)

def productEquiv (M : DG k) (i : ℤ) : signedPiece M i ≃ₗ[k] rows M i where
  toFun f := ⟨values (M := M) f.val, row_iff.mpr fun n => f.property.1 _ _ (gen_degree k n)⟩
  invFun x := ⟨extend M.M i x.val, extend_signed M.M i (row_iff.mp x.property)⟩
  left_inv f := Subtype.ext (signed_ext M.M (extend_signed M.M i
    (y := values (M := M) f.val) (fun n => f.property.1 _ _ (gen_degree k n))) f.property
      (fun n => extend_gen _ _ _ n))
  right_inv _ := Subtype.ext (funext fun n => extend_gen _ _ _ n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem values_d {f : P k →ₗ[k] M.V} (hf : signed M.M i f) :
    values (M := M) (homDiff M.M i f) = boundary M (values (M := M) f) := by
  funext n
  cases n with
  | zero => simp [boundary_zero, values, homDiff, (d_gen k).1]
  | succ n => exact homDiff_succ M.M hf n


theorem pre_period {f : P k →ₗ[k] M.V} (hf : signed M.M i f) :
    signed M.M (i+2) (f.comp (periodMap k).val) ∧
      values (M := M) (f.comp (periodMap k).val) =
        action (hom M) Polynomial.X (values (M := M) f) := by
  constructor
  · constructor
    · intro j x hx
      rw [show j+(i+2)=j+2+i by omega]
      exact hf.1 _ _ (step_degree k hx)
    · intro x
      change f (step k ((ε : k[ε]) • x)) = sign k (i+2) • M.M.act (f (step k x))
      rw [step_scalar, hf.2, show i+2=i+1+1 by omega, sign_succ, sign_succ, neg_neg]
  · rw [action_X]
    have h : step k (gen k 0) = 0 := by
      apply Finsupp.ext
      intro n
      simp [step_apply, gen, Finsupp.single_apply]
    change values (M := M) (f.comp (step k)) = advance M _
    funext n
    cases n <;> simp [advance_zero, advance_succ, values, h, step_gen]

theorem hom_acyclic (h : acyclic M.M) {x : Seq M} (hx : x ∈ rows M i)
    (hc : boundary M x = 0) :
    ∃ y ∈ rows M (i-1), boundary M y = x := by
  let f := extend M.M i x
  have hf : signed M.M i f := extend_signed _ _ (row_iff.mp hx)
  have ev : values (M := M) f = x := funext (extend_gen _ _ _)
  have e : homDiff M.M i f = 0 := by
    apply signed_ext M.M (homDiff_signed _ hf) ((signedPiece M _).zero_mem)
    exact congrFun ((values_d hf).trans (by rw [ev,hc]; rfl))
  obtain ⟨g,hg,he⟩ := k_projective M.M h hf e
  refine ⟨values (M := M) g, row_iff.mpr fun n => hg.1 _ _ (gen_degree k n),?_⟩
  rw [← values_d hg, he, ev]

end
end GLCSpectral.Koszul
