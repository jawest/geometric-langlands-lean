import GLCSpectralFreeLocalization

/-!
# Signed shifts and cohomology in all degrees

The convention is X[n]ʲ = Xʲ⁺ⁿ. Both the differential and the degree
−1 action carry the shift sign. Thus a generator of A[−n] is in degree n.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {k : Type u} [Field k] {X Y Z : DG k}

variable (n : ℤ)

theorem sign_sq (K : Type u) [Field K] : sign K n * sign K n = 1 := by
  rw [sign, ← mul_zpow]
  simp

theorem sign_neg (K : Type u) [Field K] : sign K (-n) = sign K n := by
  simp [sign, zpow_neg, ← inv_zpow]

theorem sign_twice {V : Type u} [AddCommGroup V] [Module k V] (x : V) :
    sign k n • sign k n • x = x := by rw [smul_smul, sign_sq, one_smul]

/-- Shift including odd degrees. -/
abbrev translated (A : DG k) : DG k where
  V := A.V
  M := {
    gr := fun j => A.M.gr (j+n)
    diff := sign k n • A.M.diff
    act := sign k n • A.M.act
    up := fun j x hx => by
      rw [add_right_comm]
      exact Submodule.smul_mem _ _ (A.M.up _ _ hx)
    down := fun j x hx => by
      rw [show j-1+n = j+n-1 by omega]
      exact Submodule.smul_mem _ _ (A.M.down _ _ hx)
    dd := by intro x; simp [A.M.dd]
    aa := by intro x; simp [A.M.aa]
    da := by intro x; simp [A.M.da] }
  generate R hz ha hg := A.generate R hz ha fun j x h => hg (j-n) x (by simpa)
  separate j x hx h := A.separate _ x hx fun l hl =>
    h l fun i hi y hy => hl (i+n) (by omega) y hy

def translateFunctor (K : Type u) [Field K] : DG K ⥤ DG K where
  obj := translated n
  map f := ⟨f.val, fun _ _ h => f.property.1 _ _ h,
    fun x => by simp [translated, f.property.2.1],
    fun x => by simp [translated, f.property.2.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem translate_qis (f : X ⟶ Y) (h : qis k f) : qis k ((translateFunctor n k).map f) := by
  constructor
  · intro j y hy hd
    have hz : Y.M.diff y = 0 := by
      rw [← sign_twice (k := k) n (Y.M.diff y)]
      change sign k n • (translated n Y).M.diff y = 0
      change (translated n Y).M.diff y = 0 at hd
      rw [hd, smul_zero]
    obtain ⟨x,hx,dx,z,hz',e⟩ := h.1 (j+n) y hy hz
    refine ⟨x,hx,by change sign k n • X.M.diff x = 0; rw [dx,smul_zero],sign k n • z,?_,?_⟩
    · change _ ∈ Y.M.gr (j-1+n)
      rw [show j-1+n = j+n-1 by omega]
      exact Submodule.smul_mem _ _ hz'
    · change sign k n • Y.M.diff (sign k n • z) + f.val x = y
      rwa [map_smul, sign_twice]
  · rintro j x hx hd ⟨z,hz,e⟩
    have hx' : X.M.diff x = 0 := by
      rw [← sign_twice (k := k) n (X.M.diff x)]
      change sign k n • (translated n X).M.diff x = 0
      change (translated n X).M.diff x = 0 at hd
      rw [hd, smul_zero]
    have he : Y.M.diff (sign k n • z) = f.val x := (map_smul _ _ _).trans e
    have t : j-1+n = j+n-1 := by omega
    obtain ⟨a,ha,da⟩ := h.2 (j+n) x hx hx'
      ⟨_,by rw [← t]; exact Submodule.smul_mem _ _ hz,he⟩
    refine ⟨sign k n • a, ?_, ?_⟩
    · change _ ∈ X.M.gr (j-1+n)
      rw [t]
      exact Submodule.smul_mem _ _ ha
    · change sign k n • X.M.diff (sign k n • a) = x
      rwa [map_smul, sign_twice]

abbrev Hdeg (A : DG k) := Hzero (translated n A)

abbrev hdegMap (f : X ⟶ Y) : Hdeg n X →ₗ[k] Hdeg n Y :=
  hzeroMap ((translateFunctor n k).map f)

theorem zdeg_iff (x : X.V) :
    x ∈ z0 (translated n X) ↔ x ∈ X.M.gr n ∧ X.M.diff x = 0 := by
  change x ∈ X.M.gr (0+n) ∧ sign k n • X.M.diff x = 0 ↔ _
  rw [zero_add]
  refine and_congr_right (fun _ => ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩)
  rw [← sign_twice (k := k) n (X.M.diff x), h, smul_zero]

theorem bdeg_iff (x : z0 (translated n X)) :
    x ∈ b0 (translated n X) ↔ ∃ t ∈ X.M.gr (n-1), X.M.diff t = x.val := by
  change (∃ t ∈ X.M.gr (-1+n), sign k n • X.M.diff t = x.val) ↔ _
  rw [show -1+n = n-1 by omega]
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨sign k n • t, Submodule.smul_mem _ _ ht, by rwa [map_smul]⟩
  · rintro ⟨t,ht,he⟩
    exact ⟨sign k n • t, Submodule.smul_mem _ _ ht, by rwa [map_smul,sign_twice]⟩

abbrev freeAt (K : Type u) [Field K] := translated (-n) (regular K)

def adjointMap (f : freeAt n k ⟶ X) : regular k ⟶ translated n X :=
  ⟨f.val, by
    refine ⟨fun j x h => f.property.1 (j+n) x (by change x ∈ part k (j+n+ -n); simpa), ?_, ?_⟩
    · intro x
      have h : f.val (sign k (-n) • (regular k).M.act x) = X.M.act (f.val x) :=
        f.property.2.1 x
      change _ = sign k n • X.M.act (f.val x)
      rw [← h, map_smul, sign_neg, sign_twice]
    · intro x
      have h : f.val (sign k (-n) • (regular k).M.diff x) = X.M.diff (f.val x) :=
        f.property.2.2 x
      change _ = sign k n • X.M.diff (f.val x)
      rw [← h, map_smul, sign_neg, sign_twice]⟩

def fromAdjoint (f : regular k ⟶ translated n X) : freeAt n k ⟶ X :=
  ⟨f.val, by
    refine ⟨?_, ?_, ?_⟩
    · intro j x hx
      have h : f.val x ∈ X.M.gr (j+ -n+n) := f.property.1 _ _ hx
      simpa using h
    · intro x
      change f.val (sign k (-n) • (regular k).M.act x) = _
      rw [map_smul, f.property.2.1, sign_neg]
      exact sign_twice n _
    · intro x
      change f.val (sign k (-n) • (regular k).M.diff x) = _
      rw [map_smul, f.property.2.2, sign_neg]
      exact sign_twice n _⟩

theorem adjoint_ht {f g : freeAt n k ⟶ X} (e : DGht (adjointMap n f) (adjointMap n g)) :
    DGht f g := by
  obtain ⟨h,hd,ha,he⟩ := e
  refine ⟨sign k n • h, ?_, ?_, ?_⟩
  · intro j x hx
    have hx' : h x ∈ X.M.gr (j+ -n-1+n) := hd _ _ hx
    rw [show j+ -n-1+n = j-1 by omega] at hx'
    exact Submodule.smul_mem _ _ hx'
  · intro x
    change sign k n • h (sign k (-n) • (regular k).M.act x) =
      -X.M.act (sign k n • h x)
    rw [sign_neg, map_smul, sign_twice, ha, map_smul]
    rfl
  · intro x
    change X.M.diff (sign k n • h x) + sign k n • h (sign k (-n) • (regular k).M.diff x) = _
    rw [sign_neg, map_smul, map_smul, sign_twice]
    exact he x

theorem freeAt_lifts (K : Type u) [Field K] : lifts (freeAt n K) := by
  intro A B w hw f
  obtain ⟨g,hg⟩ := regular_lifts K _ (translate_qis n w hw) (adjointMap n f)
  exact ⟨fromAdjoint n g, adjoint_ht n (f := f) (g := fromAdjoint n g ≫ w) hg⟩

end
end GLCSpectral
