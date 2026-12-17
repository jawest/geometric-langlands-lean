import GLCSpectralLocalization
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The free exterior dg module and evaluation at the unit

Strict maps from the regular module are degree-zero cycles. A primitive
of the difference at 1 extends to a signed homotopy on the whole module.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

abbrev regular (K : Type u) [Field K] : DG K where
  V := K[ε]
  M := {
    gr := part K
    diff := dA K
    act := (ε : K[ε]) • (LinearMap.id : K[ε] →ₗ[K] K[ε])
    up := fun _ _ _ => Submodule.zero_mem _
    down := fun j x h => by
      rw [show j-1 = -1+j by omega]
      exact graded_mul K (generators K).2.1 h
    dd := fun _ => rfl
    aa := fun x => by simp [← mul_assoc]
    da := fun x => by simp [dA] }
  generate := by
    intro R _ ha hg a
    rw [(coordinates K a _ _).mpr ⟨rfl,rfl⟩]
    exact ha _ _ (hg 0 _ (Submodule.smul_mem _ _ (generators K).1))
      (hg (-1) _ (Submodule.smul_mem _ _ (generators K).2.1))
  separate := by
    intro j a ha h
    apply TrivSqZeroExt.ext
    · by_cases hj : j = 0
      · exact h (aug K).toLinearMap (fun i hi b hb => hb.1 (by omega))
      · exact ha.1 hj
    · by_cases hj : j = -1
      · exact h (TrivSqZeroExt.sndHom K K) (fun i hi b hb => hb.2 (by omega))
      · exact ha.2 hj

def z0 (A : DG k) : Submodule k A.V := A.M.gr 0 ⊓ LinearMap.ker A.M.diff

def b0 (A : DG k) : Submodule k (z0 A) where
  carrier := {x | ∃ t ∈ A.M.gr (-1), A.M.diff t = x.val}
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a+b, Submodule.add_mem _ ha hb, by rw [map_add,ea,eb]; rfl⟩
  smul_mem' := by
    rintro r x ⟨a,ha,ea⟩
    exact ⟨r • a, Submodule.smul_mem _ r ha, by rw [map_smul,ea]; rfl⟩

abbrev Hzero (A : DG k) := z0 A ⧸ b0 A

def cycleMap (f : X ⟶ Y) : z0 X →ₗ[k] z0 Y where
  toFun x := ⟨f.val x.val, f.property.1 _ _ x.property.1, by
    change Y.M.diff _ = 0
    rw [← f.property.2.2, show X.M.diff x.val = 0 from x.property.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def hzeroMap (f : X ⟶ Y) : Hzero X →ₗ[k] Hzero Y :=
  (b0 X).mapQ (b0 Y) (cycleMap f) (by
    rintro x ⟨t,ht,he⟩
    exact ⟨f.val t, f.property.1 _ _ ht, by rw [← f.property.2.2, he]; rfl⟩)

def evalOne (f : regular k ⟶ X) : z0 X :=
  ⟨f.val 1, f.property.1 _ _ (generators k).1, by
    change X.M.diff _ = 0
    rw [← f.property.2.2]
    exact map_zero _⟩

theorem cell_degree (i : ℤ) {x : X.V} (hx : x ∈ X.M.gr i) (j : ℤ)
    (a : k[ε]) (ha : a ∈ part k j) : cell X.M i x a ∈ X.M.gr (j+i) := by
  apply Submodule.add_mem
  · by_cases h : j = 0
    · rw [h, zero_add]
      exact Submodule.smul_mem _ _ hx
    · rw [ha.1 h, zero_smul]
      exact Submodule.zero_mem _
  · by_cases h : j = -1
    · rw [h, show -1+i = i-1 by omega]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (X.M.down _ _ hx))
    · rw [ha.2 h, zero_smul]
      exact Submodule.zero_mem _

def freeMap (x : z0 X) : regular k ⟶ X :=
  ⟨cell X.M 0 x.val, by
    refine ⟨fun j a ha => by simpa using cell_degree (X := X) 0 x.property.1 j a ha, ?_, ?_⟩
    · intro a
      change cell X.M 0 x.val (ε * a) = _
      simp [cell, sign, X.M.aa]
    · intro a
      change cell X.M 0 x.val 0 = _
      simp [cell, X.M.da, show X.M.diff x.val = 0 from x.property.2]⟩

theorem freeMap_one (x : z0 X) : evalOne (freeMap x) = x := by
  apply Subtype.ext
  change cell X.M 0 x.val 1 = _
  simp [cell]

theorem evaluate_formula (f : regular k ⟶ X) (a : k[ε]) :
    f.val a = a.fst • f.val 1 + a.snd • X.M.act (f.val 1) := by
  have he : f.val ε = X.M.act (f.val 1) := by
    have h := f.property.2.1 1
    change f.val (ε * 1) = _ at h
    rwa [mul_one] at h
  conv => lhs; rw [(coordinates k a _ _).mpr ⟨rfl,rfl⟩]
  rw [map_add, map_smul, map_smul, he]

def unitCycles (A : DG k) : (regular k ⟶ A) ≃ z0 A where
  toFun := evalOne
  invFun := freeMap
  right_inv := freeMap_one
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change cell A.M 0 (f.val 1) a = f.val a
    rw [evaluate_formula f a]
    simp [cell, sign]

theorem regular_ht (f g : regular k ⟶ X) :
    DGht f g ↔ evalOne f - evalOne g ∈ b0 X := by
  constructor
  · rintro ⟨h, hd, _, he⟩
    refine ⟨h 1, hd 0 1 (generators k).1, ?_⟩
    have ht := he 1
    change X.M.diff (h 1) + h 0 = _ at ht
    rw [map_zero, add_zero] at ht
    exact ht
  · rintro ⟨t,ht,he⟩
    change X.M.diff t = f.val 1 - g.val 1 at he
    refine ⟨cell X.M (-1) t, fun j a ha => cell_degree (X := X) _ ht j a ha, ?_, ?_⟩
    · intro a
      change cell X.M (-1) t (ε * a) = _
      simp [cell, sign, X.M.aa]
    · intro a
      change X.M.diff (cell X.M (-1) t a) + cell X.M (-1) t 0 = _
      rw [evaluate_formula f a, evaluate_formula g a]
      simp [cell, sign, X.M.da, he, smul_sub]
      abel

theorem regular_lifts (K : Type u) [Field K] : lifts (regular K) := by
  intro A B u hu f
  obtain ⟨x,hx,hd,t,ht,he⟩ := hu.1 0 _ (evalOne f).property.1 (evalOne f).property.2
  let z : z0 A := ⟨x,hx,hd⟩
  refine ⟨freeMap z, (regular_ht _ _).mpr ⟨t,ht,?_⟩⟩
  change B.M.diff t = (evalOne f).val - u.val (evalOne (freeMap z)).val
  rw [freeMap_one]
  exact eq_sub_iff_add_eq.mpr he

end
end GLCSpectral
