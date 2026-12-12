import GLCDgMappingInvariance
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Binary sums on full linear mapping complexes

In either variable the comparison with a binary biproduct is an actual
isomorphism of cochain complexes. The forward and inverse maps use the
canonical projections and inclusions, in the variance-appropriate order.
-/

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
set_option warningAsError true

universe r v u

namespace GLCFoundations

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [Ring R] [Linear R A]
variable {E F G H : CochainComplex A ℤ}

theorem precompose_add (f g : E ⟶ F) :
    precompose (R := R) (G := G) (f+g) = precompose f + precompose g := by
  ext1 n
  ext z
  change (Cochain.ofHom (f+g)).comp z (zero_add n) =
    (Cochain.ofHom f).comp z (zero_add n) + (Cochain.ofHom g).comp z (zero_add n)
  rw [Cochain.ofHom_add, Cochain.add_comp]

theorem postcompose_add (f g : G ⟶ H) :
    postcompose (R := R) (F := F) (f+g) = postcompose f + postcompose g := by
  ext1 n
  ext z
  change z.comp (Cochain.ofHom (f+g)) (add_zero n) =
    z.comp (Cochain.ofHom f) (add_zero n) + z.comp (Cochain.ofHom g) (add_zero n)
  rw [Cochain.ofHom_add, Cochain.comp_add]

@[simp] theorem precompose_zero :
    precompose (R := R) (G := G) (0 : E ⟶ F) = 0 := by
  ext1 n
  ext z
  change (Cochain.ofHom (0 : E ⟶ F)).comp z (zero_add n) = 0
  rw [Cochain.ofHom_zero, Cochain.zero_comp]

@[simp] theorem postcompose_zero :
    postcompose (R := R) (F := F) (0 : G ⟶ H) = 0 := by
  ext1 n
  ext z
  change z.comp (Cochain.ofHom (0 : G ⟶ H)) (add_zero n) = 0
  rw [Cochain.ofHom_zero, Cochain.comp_zero]

private noncomputable def pairSplitIso {C : Type*} [Category C] [Preadditive C]
    {W X Y : C} [HasBinaryBiproduct X Y]
    (p : W ⟶ X) (q : W ⟶ Y) (i : X ⟶ W) (j : Y ⟶ W)
    (hi : i ≫ p = 𝟙 X) (hj : j ≫ q = 𝟙 Y) (hij : i ≫ q = 0) (hji : j ≫ p = 0)
    (ht : p ≫ i + q ≫ j = 𝟙 W) : W ≅ X ⊞ Y where
  hom := biprod.lift p q
  inv := biprod.desc i j
  hom_inv_id := by rw [biprod.lift_desc, ht]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, hi, hj, hij, hji]

section Biprod
variable [HasBinaryBiproducts A]

/-- Mapping into a binary sum splits the full Hom complex by postcomposition
with the two projections. -/
noncomputable def linearHomTargetBiprodIso (E F G : CochainComplex A ℤ) :
    linearHomComplex R E (F ⊞ G) ≅ linearHomComplex R E F ⊞ linearHomComplex R E G :=
  pairSplitIso (postcompose biprod.fst) (postcompose biprod.snd)
    (postcompose biprod.inl) (postcompose biprod.inr)
    (by rw [← postcompose_comp, biprod.inl_fst, postcompose_id])
    (by rw [← postcompose_comp, biprod.inr_snd, postcompose_id])
    (by rw [← postcompose_comp, biprod.inl_snd, postcompose_zero])
    (by rw [← postcompose_comp, biprod.inr_fst, postcompose_zero])
    (by rw [← postcompose_comp, ← postcompose_comp, ← postcompose_add, biprod.total, postcompose_id])

/-- Mapping out of a binary sum splits the full Hom complex by precomposition
with the two inclusions. -/
noncomputable def linearHomSourceBiprodIso (E F G : CochainComplex A ℤ) :
    linearHomComplex R (E ⊞ F) G ≅ linearHomComplex R E G ⊞ linearHomComplex R F G :=
  pairSplitIso (precompose biprod.inl) (precompose biprod.inr)
    (precompose biprod.fst) (precompose biprod.snd)
    (by rw [← precompose_comp, biprod.inl_fst, precompose_id])
    (by rw [← precompose_comp, biprod.inr_snd, precompose_id])
    (by rw [← precompose_comp, biprod.inr_fst, precompose_zero])
    (by rw [← precompose_comp, biprod.inl_snd, precompose_zero])
    (by rw [← precompose_comp, ← precompose_comp, ← precompose_add, biprod.total, precompose_id])

@[reassoc (attr := simp)] theorem linearHomTargetBiprodIso_hom_fst (E F G : CochainComplex A ℤ) :
    (linearHomTargetBiprodIso R E F G).hom ≫ biprod.fst = postcompose biprod.fst :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)] theorem linearHomTargetBiprodIso_hom_snd (E F G : CochainComplex A ℤ) :
    (linearHomTargetBiprodIso R E F G).hom ≫ biprod.snd = postcompose biprod.snd :=
  biprod.lift_snd _ _

@[reassoc (attr := simp)] theorem linearHomTargetBiprodIso_inl_inv (E F G : CochainComplex A ℤ) :
    biprod.inl ≫ (linearHomTargetBiprodIso R E F G).inv = postcompose biprod.inl :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)] theorem linearHomTargetBiprodIso_inr_inv (E F G : CochainComplex A ℤ) :
    biprod.inr ≫ (linearHomTargetBiprodIso R E F G).inv = postcompose biprod.inr :=
  biprod.inr_desc _ _

@[reassoc (attr := simp)] theorem linearHomSourceBiprodIso_hom_fst (E F G : CochainComplex A ℤ) :
    (linearHomSourceBiprodIso R E F G).hom ≫ biprod.fst = precompose biprod.inl :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)] theorem linearHomSourceBiprodIso_hom_snd (E F G : CochainComplex A ℤ) :
    (linearHomSourceBiprodIso R E F G).hom ≫ biprod.snd = precompose biprod.inr :=
  biprod.lift_snd _ _

@[reassoc (attr := simp)] theorem linearHomSourceBiprodIso_inl_inv (E F G : CochainComplex A ℤ) :
    biprod.inl ≫ (linearHomSourceBiprodIso R E F G).inv = precompose biprod.fst :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)] theorem linearHomSourceBiprodIso_inr_inv (E F G : CochainComplex A ℤ) :
    biprod.inr ≫ (linearHomSourceBiprodIso R E F G).inv = precompose biprod.snd :=
  biprod.inr_desc _ _

/-- Target splitting commutes with changing the source. -/
theorem linearHomTargetBiprodIso_naturality_source (f : H ⟶ E) :
    precompose (R := R) f ≫ (linearHomTargetBiprodIso R H F G).hom =
      (linearHomTargetBiprodIso R E F G).hom ≫ biprod.map (precompose f) (precompose f) := by
  apply biprod.hom_ext <;> simp only [Category.assoc, biprod.map_fst, biprod.map_snd,
    linearHomTargetBiprodIso_hom_fst, linearHomTargetBiprodIso_hom_snd,
    linearHomTargetBiprodIso_hom_fst_assoc, linearHomTargetBiprodIso_hom_snd_assoc,
    precompose_postcompose]

/-- Source splitting commutes with changing the target. -/
theorem linearHomSourceBiprodIso_naturality_target (g : G ⟶ H) :
    postcompose (R := R) g ≫ (linearHomSourceBiprodIso R E F H).hom =
      (linearHomSourceBiprodIso R E F G).hom ≫ biprod.map (postcompose g) (postcompose g) := by
  apply biprod.hom_ext <;> simp only [Category.assoc, biprod.map_fst, biprod.map_snd,
    linearHomSourceBiprodIso_hom_fst, linearHomSourceBiprodIso_hom_snd,
    linearHomSourceBiprodIso_hom_fst_assoc, linearHomSourceBiprodIso_hom_snd_assoc,
    precompose_postcompose]

end Biprod
end GLCFoundations
