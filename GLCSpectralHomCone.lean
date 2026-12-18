import GLCSpectralProductHom

/-! # Functoriality and signed cone coordinates for the product Hom complex -/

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

variable (w : M ⟶ N)

def post : Morph (hom M) (hom N) where
  f := { toFun := fun x n => w.val (x n)
         map_add' := by intros; funext; simp
         map_smul' := by intros; funext; simp }
  degree j x hx := row_iff.mpr fun n => w.property.1 _ _ (row_iff.mp hx n)
  chain x := by
    funext n
    change w.val (boundary M x n) = boundary N (fun j => w.val (x j)) n
    cases n <;> simp [boundary_zero, boundary_succ, w.property.2.1, w.property.2.2]
  linear x := by
    funext n
    cases n with
    | zero => exact map_zero w.val
    | succ n => rfl

theorem post_apply (x : Seq M) (n : ℕ) : (post w).f x n = w.val (x n) := rfl

def join (y : Seq N) (x : Seq M) : Seq (dgCone w) := fun n => (y n,x n)

def splitCone : Seq (dgCone w) ≃ₗ[k] Seq N × Seq M where
  toFun z := (fun n => (z n).1,fun n => (z n).2)
  invFun z := join w z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem join_degree (y : Seq N) (x : Seq M) :
    join w y x ∈ rows (dgCone w) i ↔ y ∈ rows N i ∧ x ∈ rows M (i+1) := by
  simp only [row_iff, join, dgCone, mixedCone, Submodule.mem_prod, add_assoc, forall_and]

theorem join_d (y : Seq N) (x : Seq M) :
    boundary (dgCone w) (join w y x) =
      join w (boundary N y + (post w).f x) (-boundary M x) := by
  funext n
  cases n with
  | zero => rw [boundary_zero]; simp [join, mixedCone, dgCone, post_apply, boundary_zero]
  | succ n =>
    rw [boundary_succ]
    apply Prod.ext <;> simp [join, dgCone, mixedCone, boundary_succ, post_apply] <;> abel

theorem join_T (y : Seq N) (x : Seq M) :
    advance (dgCone w) (join w y x) = join w (advance N y) (advance M x) := by
  funext n
  cases n <;> rfl

theorem split_polynomial (p : Polynomial k) (z : Seq (dgCone w)) :
    splitCone w (action (hom (dgCone w)) p z) =
      (action (hom N) p (splitCone w z).1,action (hom M) p (splitCone w z).2) := by
  have h (a : Seq (dgCone w)) : splitCone w (advance (dgCone w) a) =
      (advance N (splitCone w a).1,advance M (splitCone w a).2) := by
    exact congrArg (splitCone w) (join_T w (splitCone w a).1 (splitCone w a).2)
  exact Prod.ext (intertwine (hom (dgCone w)) (hom N) ((LinearMap.fst k _ _).comp (splitCone w).toLinearMap)
    (fun a => congrArg Prod.fst (h a)) p z)
    (intertwine (hom (dgCone w)) (hom M) ((LinearMap.snd k _ _).comp (splitCone w).toLinearMap)
    (fun a => congrArg Prod.snd (h a)) p z)

end
end GLCSpectral.Koszul
