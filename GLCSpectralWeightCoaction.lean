import GLCSpectralWeightLaurent

/-! # Strict Laurent comodules on exterior dg modules -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}
open scoped TensorProduct DirectSum
open LaurentPolynomial
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Laurent monomials have cochain degree zero. The two dg operators
commute with the coaction on the first tensor factor. -/
structure Coacted (k : Type u) [Field k] where
  base : DG k
  ρ : base.V →ₗ[k] base.V ⊗[k] L k
  counit : ∀ x, fold k base.V (ρ x) = x
  assoc : ∀ x, ρ.rTensor (L k) (ρ x) = duplicate k _ (ρ x)
  graded : ∀ j, ∀ x ∈ base.M.gr j, ∀ i, extract k _ i (ρ x) ∈ base.M.gr j
  diff : ∀ x, ρ (base.M.diff x) = base.M.diff.rTensor (L k) (ρ x)
  act : ∀ x, ρ (base.M.act x) = base.M.act.rTensor (L k) (ρ x)

variable (A : Coacted k)

def project (i : ℤ) : A.base ⟶ A.base :=
  ⟨(extract k _ i).comp A.ρ,fun j x h => A.graded j x h i,by
    intro x
    rw [LinearMap.comp_apply,A.act,extract_map]
    rfl,by
    intro x
    rw [LinearMap.comp_apply,A.diff,extract_map]
    rfl⟩

theorem project_eigen (d : ℤ) (x : A.base.V) :
    A.ρ ((project A d).val x) = (project A d).val x ⊗ₜ[k] T d := by
  change A.ρ (extract k _ d (A.ρ x)) = _
  rw [← extract_map,A.assoc,extract_dup]
  rfl

theorem project_weight {x : A.base.V} {d : ℤ} (h : A.ρ x = x ⊗ₜ[k] T d) (i : ℤ) :
    (project A i).val x = if d = i then x else 0 := by
  change extract k _ i (A.ρ x) = _
  rw [h,extract_T]

theorem project_product (i d : ℤ) (x : A.base.V) :
    (project A i).val ((project A d).val x) = if d = i then (project A d).val x else 0 :=
  project_weight A (project_eigen A d x) i

def weights (x : A.base.V) : Finset ℤ := (coords k _ (A.ρ x)).support

theorem project_off (x : A.base.V) (i : ℤ) (h : i ∉ weights A x) :
    (project A i).val x = 0 := Finsupp.not_mem_support_iff.mp h

theorem project_sum (x : A.base.V) :
    ∑ i ∈ weights A x, (project A i).val x = x := by
  have e := congrArg (fold k A.base.V) (tensor_expansion (A.ρ x))
  rw [map_sum,A.counit] at e
  simp only [fold_T] at e
  exact e

def Equivariant {A B : Coacted k} (f : A.base ⟶ B.base) : Prop :=
  ∀ x, B.ρ (f.val x) = f.val.rTensor (L k) (A.ρ x)

theorem equivariant_iff {A B : Coacted k} (f : A.base ⟶ B.base) :
    Equivariant (A := A) (B := B) f ↔
    ∀ i x, (project B i).val (f.val x) = f.val ((project A i).val x) := by
  constructor
  · intro h i x
    change extract k _ i (B.ρ (f.val x)) = _
    rw [h,extract_map]
    rfl
  · intro h x
    apply (coords k _).injective
    apply Finsupp.ext
    intro d
    change extract k _ d _ = extract k _ d _
    rw [extract_map]
    exact h d x

instance coactedCategory : Category (Coacted k) where
  Hom X Y := {f : X.base ⟶ Y.base // Equivariant (A := X) (B := Y) f}
  id X := ⟨𝟙 X.base,(equivariant_iff _).mpr (fun _ _ => rfl)⟩
  comp {X Y Z} f g := ⟨f.val ≫ g.val,(equivariant_iff _).mpr (by
    intro i x
    change (project Z i).val (g.val.val (f.val.val x)) =
      g.val.val (f.val.val ((project X i).val x))
    rw [(equivariant_iff _).mp g.property,(equivariant_iff _).mp f.property])⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end
end GLCSpectral.Weight
