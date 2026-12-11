import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# First enriched foundation: the linear mapping complex

For cochain complexes in an R-linear category, retain the R-module
structure on Mathlib's graded cochains and differential. This is the
underived mapping complex on chosen complexes, not RHom on their
derived category or a mapping complex for the geometric inputs.
-/

open CategoryTheory
open CochainComplex.HomComplex
set_option warningAsError true

universe v u

namespace GLCFoundations

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type*) [Ring R] [Linear R A]
variable (F G : CochainComplex A ℤ)

/-- The differential and its signs are inherited from Mathlib. -/
def linearHomComplex : CochainComplex (ModuleCat R) ℤ where
  X i := ModuleCat.of R (Cochain F G i)
  d i j := ModuleCat.ofHom (δ_hom R F G i j)
  shape i j hij := by ext; simp [δ_shape _ _ hij]
  d_comp_d' i j k _ _ := by ext; simp [δ_δ]

/-- Forgetting the scalar action recovers Mathlib's mapping complex,
including its differential. -/
theorem forget_linearHomComplex :
    ((forget₂ (ModuleCat R) AddCommGrp).mapHomologicalComplex _).obj
      (linearHomComplex R F G) = CochainComplex.HomComplex F G := rfl

-- Chain maps give closed degree-zero elements of the constructed complex.
example (f : F ⟶ G) :
    ((linearHomComplex R F G).d 0 1).hom (Cochain.ofHom f) = 0 := by
  change δ 0 1 (Cochain.ofHom f) = 0
  simp

variable {R F G}

/-- Precomposition by a chain map is linear and commutes with the differential. -/
def precompose {F' : CochainComplex A ℤ} (f : F' ⟶ F) :
    linearHomComplex R F G ⟶ linearHomComplex R F' G where
  f n := ModuleCat.ofHom
    { toFun := fun z => (Cochain.ofHom f).comp z (zero_add n)
      map_add' := fun x y => Cochain.comp_add _ x y _
      map_smul' := fun r z => Cochain.comp_smul _ r z _ }
  comm' i j _ := by
    ext z
    exact δ_ofHom_comp f z j

/-- Postcomposition by a chain map is linear and commutes with the differential. -/
def postcompose {G' : CochainComplex A ℤ} (g : G ⟶ G') :
    linearHomComplex R F G ⟶ linearHomComplex R F G' where
  f n := ModuleCat.ofHom
    { toFun := fun z => z.comp (Cochain.ofHom g) (add_zero n)
      map_add' := fun x y => Cochain.add_comp x y _ _
      map_smul' := fun r z => Cochain.smul_comp r z _ _ }
  comm' i j _ := by
    ext z
    exact δ_comp_ofHom z g j

@[simp]
theorem precompose_id : precompose (R := R) (G := G) (𝟙 F) = 𝟙 _ := by
  ext1 n
  ext z
  change (Cochain.ofHom (𝟙 F)).comp z (zero_add n) = z
  simp

@[simp]
theorem postcompose_id : postcompose (R := R) (F := F) (𝟙 G) = 𝟙 _ := by
  ext1 n
  ext z
  change z.comp (Cochain.ofHom (𝟙 G)) (add_zero n) = z
  simp

theorem precompose_comp {E H : CochainComplex A ℤ} (f : E ⟶ H) (g : H ⟶ F) :
    precompose (R := R) (G := G) (f ≫ g) = precompose g ≫ precompose f := by
  ext1 n
  ext z
  change (Cochain.ofHom (f ≫ g)).comp z (zero_add n) =
    (Cochain.ofHom f).comp ((Cochain.ofHom g).comp z (zero_add n)) (zero_add n)
  simp

theorem postcompose_comp {H J : CochainComplex A ℤ} (f : G ⟶ H) (g : H ⟶ J) :
    postcompose (R := R) (F := F) (f ≫ g) = postcompose f ≫ postcompose g := by
  ext1 n
  ext z
  change z.comp (Cochain.ofHom (f ≫ g)) (add_zero n) =
    (z.comp (Cochain.ofHom f) (add_zero n)).comp (Cochain.ofHom g) (add_zero n)
  simp

theorem precompose_postcompose {E H : CochainComplex A ℤ} (f : E ⟶ F) (g : G ⟶ H) :
    precompose (R := R) f ≫ postcompose g = postcompose g ≫ precompose f := by
  ext1 n
  ext z
  change ((Cochain.ofHom f).comp z (zero_add n)).comp (Cochain.ofHom g) (add_zero n) =
    (Cochain.ofHom f).comp (z.comp (Cochain.ofHom g) (add_zero n)) (zero_add n)
  simp

/-- With the source fixed, the mapping complex is covariant in the target. -/
def mappingInTarget (R : Type*) [Ring R] [Linear R A] (F : CochainComplex A ℤ) :
    CochainComplex A ℤ ⥤ CochainComplex (ModuleCat R) ℤ where
  obj G := linearHomComplex R F G
  map g := postcompose g
  map_id _ := postcompose_id
  map_comp f g := postcompose_comp f g

/-- The mapping complex is contravariant in the source and covariant in the target. -/
def mappingBifunctor (R : Type*) [Ring R] [Linear R A] :
    (CochainComplex A ℤ)ᵒᵖ ⥤
      (CochainComplex A ℤ ⥤ CochainComplex (ModuleCat R) ℤ) where
  obj F := mappingInTarget R F.unop
  map f :=
    { app := fun _ => precompose f.unop
      naturality := fun _ _ g => (precompose_postcompose f.unop g).symm }
  map_id _ := by apply NatTrans.ext; funext G; exact precompose_id (R := R) (G := G)
  map_comp f g := by apply NatTrans.ext; funext G; exact precompose_comp (R := R) (G := G) g.unop f.unop

end GLCFoundations
