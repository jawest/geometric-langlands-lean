import GLCCurveConnectionGlue

/-!
# Horizontal maps on a finite principal-open cover

Use the given bundle identifications on each chart, including for the
differential target. The overlap test only concerns the underlying maps.
-/

open TensorProduct KaehlerDifferential GLCCurveModuleGlue
namespace GLCCurveConnectionGlue
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {M : Type v} [AddCommGroup M] [Module A M]
  {N : Type w} [AddCommGroup N] [Module A N]
  (C : M →+ (Ω[A⁄k] ⊗[A] M)) (H : N →+ (Ω[A⁄k] ⊗[A] N)) (f : M →ₗ[A] N)

def defect : M →+ (Ω[A⁄k] ⊗[A] N) :=
  H.comp f.toAddMonoidHom - (f.lTensor (Ω[A⁄k])).toAddMonoidHom.comp C

theorem defect_apply (x : M) :
    defect C H f x = H (f x) - f.lTensor (Ω[A⁄k]) (C x) := rfl

def Horizontal : Prop := ∀ x, H (f x) = f.lTensor (Ω[A⁄k]) (C x)

theorem horizontal_iff_zero : Horizontal C H f ↔ ∀ x, defect C H f x = 0 := by
  simp only [Horizontal, defect_apply, sub_eq_zero]

theorem defect_smul (hc : Leibniz k A M C) (hh : Leibniz k A N H) (a : A) (x : M) :
    defect C H f (a • x) = a • defect C H f x := by
  rw [defect_apply, f.map_smul, hh, hc, map_add, map_smul, LinearMap.lTensor_tmul,
    add_sub_add_right_eq_sub, defect_apply, smul_sub]

section Chart
variable {B : Type u} [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  {P Q : Type*} [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
  (e : (B ⊗[A] M) ≃ₗ[B] P) (j : (B ⊗[A] N) ≃ₗ[B] Q)
  (F : P →+ (Ω[B⁄k] ⊗[B] P)) (J : Q →+ (Ω[B⁄k] ⊗[B] Q)) (g : P →ₗ[B] Q)

variable (k) in
def readForm : (Ω[B⁄k] ⊗[B] P) ≃ₗ[B] (Ω[B⁄k] ⊗[A] M) :=
  (TensorProduct.congr (LinearEquiv.refl B (Ω[B⁄k])) e.symm).trans
    (AlgebraTensorModule.cancelBaseChange A B B (Ω[B⁄k]) M)

def Restricts : Prop := ∀ x : M,
  readForm k e (F (e (1 ⊗ₜ[A] x))) = forms k A M B (C x)

/-- Use the pure tensor formula produced by effective_connection or effective_projective. -/
theorem restricts_of_pure (h : ∀ (b : B) (x : M),
    AlgebraTensorModule.cancelBaseChange A B B (Ω[B⁄k]) M
      (reframe k A M B e F (b ⊗ₜ[A] x)) =
    b • forms k A M B (C x) + D k B b ⊗ₜ[A] x) : Restricts C e F := by
  intro x
  have hx := h 1 x
  rw [one_smul, Derivation.map_one_eq_zero, zero_tmul, add_zero] at hx
  exact hx

def Agrees : Prop := ∀ z, g (e z) = j (f.baseChange B z)

def generators : M →ₗ[A] (B ⊗[A] N) :=
  ((j.symm.toLinearMap.comp (g.comp e.toLinearMap)).restrictScalars A).comp
    (TensorProduct.mk A B M 1)

theorem agrees_iff : Agrees f e j g ↔
    (TensorProduct.mk A B N 1).comp f = generators e j g := by
  constructor
  · intro h
    apply LinearMap.ext
    intro m
    change 1 ⊗ₜ[A] f m = j.symm (g (e (1 ⊗ₜ[A] m)))
    rw [h, LinearMap.baseChange_tmul, LinearEquiv.symm_apply_apply]
  · intro h z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul b m =>
      have hm : 1 ⊗ₜ[A] f m = j.symm (g (e (1 ⊗ₜ[A] m))) := LinearMap.congr_fun h m
      have he : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, e.map_smul, g.map_smul, map_smul, j.map_smul, LinearMap.baseChange_tmul,
        hm, LinearEquiv.apply_symm_apply]

theorem read_map (hg : Agrees f e j g) (t : Ω[B⁄k] ⊗[B] P) :
    readForm k j (g.lTensor (Ω[B⁄k]) t) =
      f.lTensor (Ω[B⁄k]) (readForm k e t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a p =>
    obtain ⟨z,rfl⟩ := e.surjective p
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, tmul_add, map_add, map_add, hx, hy, map_add, map_add]
    | tmul b m =>
      simp only [LinearMap.lTensor_tmul, hg _, LinearMap.baseChange_tmul, readForm,
        LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        LinearEquiv.symm_apply_apply, AlgebraTensorModule.cancelBaseChange_tmul]

theorem forms_map (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    (t : Ω[A⁄k] ⊗[A] M) :
    forms k A N B (f.lTensor (Ω[A⁄k]) t) =
      f.lTensor (Ω[B⁄k]) (forms k A M B t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a m => rfl

theorem read_defect (hc : Restricts C e F) (hh : Restricts H j J)
    (hg : Agrees f e j g) (m : M) :
    readForm k j (defect F J g (e (1 ⊗ₜ[A] m))) = forms k A N B (defect C H f m) := by
  rw [defect_apply, map_sub, hg, LinearMap.baseChange_tmul, hh, read_map f e j g hg,
    hc, defect_apply, map_sub, forms_map]

omit [Algebra k A] [IsScalarTower k A B] in
theorem horizontal_of_generators (hF : Leibniz k B P F) (hJ : Leibniz k B Q J)
    (h : ∀ m : M, defect F J g (e (1 ⊗ₜ[A] m)) = 0) : Horizontal F J g := by
  apply (horizontal_iff_zero F J g).mpr
  intro p
  obtain ⟨z,rfl⟩ := e.surjective p
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul b m =>
    have he : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, e.map_smul, defect_smul F J g hF hJ, h, smul_zero]

end Chart

section Cover
variable {s : Set A} (B : s → Type u) [∀ r, CommRing (B r)] [∀ r, Algebra A (B r)]
    [∀ r : s, IsLocalization (.powers r.val) (B r)]
    {P Q : s → Type*} [∀ r, AddCommGroup (P r)] [∀ r, Module (B r) (P r)]
    [∀ r, AddCommGroup (Q r)] [∀ r, Module (B r) (Q r)]
    (e : ∀ r, (B r ⊗[A] M) ≃ₗ[B r] P r) (j : ∀ r, (B r ⊗[A] N) ≃ₗ[B r] Q r)
    (g : ∀ r, P r →ₗ[B r] Q r)
local notation "ρ" => (fun r : s => TensorProduct.mk A (B r) N 1)

/-- Conjugate the maps to the prescribed modules before comparing them on double opens. -/
def MatchingMaps : Prop := ∀ m, Matches ρ (fun r => generators (e r) (j r) (g r) m)

theorem matching_of_agrees (hg : ∀ r, Agrees f (e r) (j r) (g r)) : MatchingMaps B e j g := by
  intro m
  have he := fun r => (agrees_iff f (e r) (j r) (g r)).mp (hg r)
  simp_rw [← he]
  exact matches_image ρ (f m)

theorem descend_linear [Finite s] (hs : Ideal.span s = ⊤) (hm : MatchingMaps B e j g) :
    ∃! f : M →ₗ[A] N, ∀ r, Agrees f (e r) (j r) (g r) := by
  simp_rw [agrees_iff]
  exact glue_hom ρ hs (fun r => generators (e r) (j r) (g r)) hm

variable [∀ r, Algebra k (B r)] [∀ r, IsScalarTower k A (B r)]
    (F : ∀ r, P r →+ (Ω[B r⁄k] ⊗[B r] P r))
    (J : ∀ r, Q r →+ (Ω[B r⁄k] ⊗[B r] Q r))
    (hc : ∀ r, Restricts C (e r) (F r)) (hh : ∀ r, Restricts H (j r) (J r))
    (hF : ∀ r, Leibniz k (B r) (P r) (F r)) (hJ : ∀ r, Leibniz k (B r) (Q r) (J r))

include hc hh hF hJ in
theorem horizontal_cover_iff (hs : Ideal.span s = ⊤)
    (hg : ∀ r, Agrees f (e r) (j r) (g r)) :
    Horizontal C H f ↔ ∀ r, Horizontal (F r) (J r) (g r) := by
  constructor
  · intro hf r
    apply horizontal_of_generators (e r) (F r) (J r) (g r) (hF r) (hJ r)
    intro m
    apply (readForm k (j r)).injective
    rw [read_defect C H f (e r) (j r) (F r) (J r) (g r) (hc r) (hh r) (hg r),
      (horizontal_iff_zero C H f).mp hf, map_zero, map_zero]
  · intro h
    apply (horizontal_iff_zero C H f).mpr
    intro m
    apply Module.eq_zero_of_isLocalized_span s hs _ (fun r => forms k A N (B r))
    intro r
    rw [← read_defect C H f (e r) (j r) (F r) (J r) (g r) (hc r) (hh r) (hg r),
      (horizontal_iff_zero _ _ _).mp (h r), map_zero]

include hc hh hF hJ in
/-- The local horizontal arrows descend uniquely precisely when their underlying
linear maps match. The equalities hold on the entire base changes. -/
theorem effective_horizontal [Finite s] (hs : Ideal.span s = ⊤) :
    (MatchingMaps B e j g ∧ ∀ r, Horizontal (F r) (J r) (g r)) ↔
    ∃! f : M →ₗ[A] N, Horizontal C H f ∧ ∀ r, Agrees f (e r) (j r) (g r) := by
  constructor
  · rintro ⟨hm,hor⟩
    obtain ⟨f,hf,hu⟩ := descend_linear B e j g hs hm
    exact ⟨f, ⟨(horizontal_cover_iff C H f B e j g F J hc hh hF hJ hs hf).mpr hor, hf⟩,
      fun u h => hu u h.2⟩
  · rintro ⟨f,⟨hor,hf⟩,_⟩
    exact ⟨matching_of_agrees f B e j g hf,
      (horizontal_cover_iff C H f B e j g F J hc hh hF hJ hs hf).mp hor⟩

end Cover
end
end GLCCurveConnectionGlue
