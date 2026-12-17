import GLCSpectralPeriodic

/-!
# The augmentation survives inversion

A class at level n with target k[2m] is read at eₙ₊ₘ. This scalar is
unchanged by the fraction transition. Postcomposition by the degree-two
map also preserves it under the two augmentation quasi-isomorphisms.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable (k : Type u) [Field k]

theorem probe_point_degree (m n : ℕ) (j : ℤ) (a : k) :
    a ∈ (evenObj n (point k m)).M.gr j ↔ (j+2*((n+m : ℕ) : ℤ) ≠ 0 → a = 0) := by
  change a ∈ (shifted k m).gr (j+2*n) ↔ _
  rw [shifted_degree,show j+2*(n : ℤ)+2*m = j+2*((n+m : ℕ) : ℤ) by omega]

def pointProbeRep (m n : ℕ) :
    (resolved k ⟶ evenObj n (point k m)) ≃ toBase k (2*((n+m : ℕ) : ℤ)) where
  toFun f := ⟨f.val,by
    have hs : signed (evenObj n (point k m)).M 0 f.val :=
      ⟨fun j x hx => by rw [add_zero]; exact f.property.1 _ _ hx,
        fun x => by rw [sign,zpow_zero,one_smul]; exact f.property.2.1 x⟩
    exact ⟨fun j x hx => (probe_point_degree k m n j _).mp (f.property.1 j x hx),
      fun a x => signed_aug (M := (evenObj n (point k m)).M) rfl hs a x⟩⟩
  invFun f := ⟨f.val,by
    refine ⟨fun j x hx => (probe_point_degree k m n j _).mpr (f.property.1 j x hx),?_,?_⟩
    · intro x
      change f.val ((ε : k[ε]) • x) = 0
      simp [f.property.2,aug_fst]
    · intro x
      change f.val ((ε : k[ε]) • step k x) = 0
      simp [f.property.2,aug_fst]⟩
  left_inv _ := rfl
  right_inv _ := rfl

def pointProbe (m n : ℕ) : evenProbe (point k m) n ≃ k :=
  let e := (pointProbeRep k m n).trans (evenHom k (n+m)).toEquiv
  { toFun := Quotient.lift e (by
      intro f g h
      apply congrArg e
      apply Subtype.ext
      exact (trivial_homotopic (k := k) (evenObj n (point k m)).M.gr f.val g.val).mp h)
    invFun := fun r => Quotient.mk _ (e.symm r)
    left_inv := by
      rintro ⟨f⟩
      exact congrArg (Quotient.mk (resolvedRelation _)) (e.symm_apply_apply f)
    right_inv := fun r => e.apply_symm_apply r }

theorem point_advance (m n : ℕ) (a : evenProbe (point k m) n) :
    pointProbe k m (n+1) (advance (point k m) n a) = pointProbe k m n a := by
  induction a using Quotient.inductionOn with
  | _ f =>
    change f.val (step k (gen k (n+1+m))) = f.val (gen k (n+m))
    rw [show n+1+m = n+m+1 by omega, step_gen]

def readFraction (m : ℕ) : fractions (point k m) → k :=
  fractionLift (fun n => pointProbe k m n) (fun n a => (point_advance k m n a).symm)

theorem fraction_point_zero (m n : ℕ) (a : evenProbe (point k m) n) :
    fraction (point k m) 0 ((pointProbe k m 0).symm (pointProbe k m n a)) =
      fraction (point k m) n a := by
  induction n with
  | zero => rw [Equiv.symm_apply_apply]
  | succ n ih =>
    let b := (pointProbe k m n).symm (pointProbe k m (n+1) a)
    have h : pointProbe k m n b = pointProbe k m (n+1) a := Equiv.apply_symm_apply _ _
    have e : advance (point k m) n b = a := (pointProbe k m _).injective
      ((point_advance k m n b).trans h)
    rw [← h,ih b,fraction_next _ n b,e]

def periodicPoint (m : ℕ) : fractions (point k m) ≃ k where
  toFun := readFraction k m
  invFun r := fraction (point k m) 0 ((pointProbe k m 0).symm r)
  left_inv := by
    rintro ⟨n,a⟩
    exact fraction_point_zero k m n a
  right_inv r := (pointProbe k m 0).apply_symm_apply r

theorem period_coefficient (n : ℕ) (f : resolved k ⟶ evenObj n (resolved k)) :
    proj k (step k (f.val (gen k (n+1)))) = proj k (f.val (gen k n)) := by
  have e : f.val (d k (gen k (n+1))) = d k (f.val (gen k (n+1))) := f.property.2.2 _
  rw [(d_gen k).2] at e
  have ha : f.val ((ε : k[ε]) • gen k n) = (ε : k[ε]) • f.val (gen k n) := f.property.2.1 _
  rw [ha] at e
  have he : ε * (f.val (gen k n) 0) = ε * (f.val (gen k (n+1)) 1) := DFunLike.congr_fun e 0
  have ht := congrArg TrivSqZeroExt.snd he.symm
  simpa [proj,coeff,step_apply] using ht

theorem period_probe (n : ℕ) : Function.Bijective (probeMap (periodMap k) n) := by
  have e₀ : Function.Bijective (probeMap (augmentation k) n) :=
    (isIso_iff_bijective _).mp (resolved_inverts k _ (even_qis n _ (augmentation_qis k)))
  have e₁ : Function.Bijective (probeMap (shiftedAug k 1) n) :=
    (isIso_iff_bijective _).mp (resolved_inverts k _ (even_qis n _ (shiftedAug_qis k 1)))
  let a := (Equiv.ofBijective _ e₀).trans (pointProbe k 0 n)
  let b := (Equiv.ofBijective _ e₁).trans (pointProbe k 1 n)
  have eq : probeMap (periodMap k) n = a.trans b.symm := by
    funext x
    apply b.injective
    rw [Equiv.trans_apply a b.symm,Equiv.apply_symm_apply]
    induction x using Quotient.inductionOn with
    | _ f => exact period_coefficient k n f
  rw [eq]
  exact Equiv.bijective _

theorem periodic_period : IsIso ((periodic k).map (periodMap k)) :=
  (isIso_iff_bijective _).mpr (periodic_bijective _ (period_probe k))

end
end GLCSpectral
