import GLCProjectiveRGammaAlign

/-! Maps from arbitrary exact cochain complexes into nonnegative complexes of injectives are null-homotopic. The source need not be bounded. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open CochainComplex
variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ}

open Preadditive HomologicalComplex
variable [L.IsStrictlyGE 0] (inj : ∀ i, Injective (L.X i)) (h : K.Acyclic) (f : K ⟶ L)

def Residual (K L : CochainComplex C ℤ) (n : ℕ) :=
  { a : K.X n ⟶ L.X n // K.d (before n) n ≫ a = 0 }

def extend (n : ℕ) (a : Residual K L n) : K.X (n+1) ⟶ L.X n :=
  letI := inj n
  ((exactAt_iff' K (before n) n (n+1) (ComplexShape.prev_eq' _ (before_succ n))
    (ComplexShape.next_eq' _ rfl)).mp (h n)).descToInjective a.val a.property

omit [L.IsStrictlyGE 0] in
theorem extend_eq (n : ℕ) (a : Residual K L n) :
    K.d n (n+1) ≫ extend inj h n a = a.val := by
  letI := inj n
  exact ((exactAt_iff' K (before n) n (n+1) (ComplexShape.prev_eq' _ (before_succ n))
    (ComplexShape.next_eq' _ rfl)).mp (h n)).comp_descToInjective a.val a.property

def residual : ∀ n, { a : Residual K L n // a.val ≫ L.d n (n+1) = f.f n ≫ L.d n (n+1) }
  | 0 => ⟨⟨f.f 0, by
      change K.d (-1) 0 ≫ f.f 0 = 0
      rw [← f.comm, (L.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_tgt (f.f (-1)) 0,
        Limits.zero_comp]⟩, rfl⟩
  | n+1 =>
    let a := residual n
    ⟨⟨f.f (n+1) - extend inj h n a.val ≫ L.d n (n+1), by
      change K.d n (n+1) ≫ _ = 0
      rw [comp_sub, ← f.comm, ← Category.assoc, extend_eq, a.property, sub_self]⟩, by
        dsimp only
        rw [sub_comp, Category.assoc]
        have sq : L.d n (n+1) ≫ L.d (↑(n+1 : ℕ)) (↑(n+1 : ℕ)+1) = 0 := L.d_comp_d _ _ _
        rw [sq, Limits.comp_zero, sub_zero]
        rfl⟩

def backward : ∀ j : ℤ, K.X (j+1) ⟶ L.X j
  | .ofNat n => extend inj h n (residual inj h f n).val
  | .negSucc _ => 0

def hom (i j : ℤ) : K.X i ⟶ L.X j :=
  if e : j+1 = i then eqToHom (congrArg K.X e.symm) ≫ backward inj h f j else 0

theorem hom_eq (j : ℤ) : hom inj h f (j+1) j = backward inj h f j := by
  simp [hom]

def null : Homotopy f 0 where
  hom := hom inj h f
  zero := by
    intro i j e
    exact dif_neg (show ¬ j+1 = i from e)
  comm := by
    intro i
    match i with
    | .negSucc n => exact (L.isZero_of_isStrictlyGE 0 _ (Int.negSucc_lt_zero n)).eq_of_tgt _ _
    | .ofNat n =>
      change f.f (n : ℤ) = dNext (n : ℤ) (hom inj h f) + prevD (n : ℤ) (hom inj h f) + _
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n+1) from rfl), hom_eq,
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (before n) n from before_succ n),
        HomologicalComplex.zero_f_apply, add_zero]
      change _ = K.d n (n+1) ≫ extend inj h n (residual inj h f n).val + _
      rw [extend_eq]
      cases n with
      | zero =>
        change _ = f.f 0 + _ ≫ L.d (-1) 0
        rw [(L.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src (L.d (-1) 0) 0,
          Limits.comp_zero, add_zero]
        rfl
      | succ n =>
        change _ = (f.f (n+1) - backward inj h f n ≫ L.d n (n+1)) +
          hom inj h f (n+1) n ≫ L.d n (n+1)
        rw [hom_eq, sub_add_cancel]
        rfl

end
end GLC1.ProjectiveLine.Cartier.RGamma
