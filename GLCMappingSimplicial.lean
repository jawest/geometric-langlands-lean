import GLCMappingComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Simplicial modules from linear Hom complexes

For a pair of cochain complexes, take the good truncation of their linear
Hom complex in degrees ≤ 0 and apply inverse Dold–Kan. Both arguments
vary by ordinary chain maps. No simplicial composition is constructed.
-/

open CategoryTheory ComplexShape
set_option warningAsError true

universe v u

namespace GLCFoundations

/-- Good truncation preserves cohomology in the retained degrees, including
the boundary. Extend back to ℤ to use the canonical inclusion into K. -/
noncomputable def goodTruncationHomologyIso {C : Type*} [Category C] [Abelian C]
    (K : CochainComplex C ℤ) (n : ℕ) :
    (K.truncLE' embeddingDownNat).homology n ≅ K.homology (-(n : ℤ)) :=
  ((K.truncLE' embeddingDownNat).extendHomologyIso embeddingDownNat (j := n) rfl).symm ≪≫
    (HomologicalComplex.homologyFunctor C (up ℤ) (embeddingDownNat.f n)).mapIso
      (K.truncLEIso embeddingDownNat).symm ≪≫
    isoOfQuasiIsoAt (K.ιTruncLE embeddingDownNat) (embeddingDownNat.f n)

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type*) [Ring R] [Linear R A]

/-- Chains in degree n come from degree −n, with cycles at n = 0. -/
noncomputable def mappingChains :
    (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ ChainComplex (ModuleCat.{v} R) ℕ :=
  uncurry.obj (mappingBifunctor (A := A) R) ⋙ embeddingDownNat.truncLE'Functor _

/-- The simplicial mapping module on chosen complexes. -/
noncomputable def simplicialMapping :
    (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ SimplicialObject (ModuleCat.{v} R) :=
  mappingChains (A := A) R ⋙ Abelian.DoldKan.Γ

/-- The Dold–Kan counit compares normalization with good truncation,
naturally in both arguments. -/
noncomputable def simplicialMappingNormalization :
    simplicialMapping (A := A) R ⋙ Abelian.DoldKan.N ≅ mappingChains (A := A) R :=
  Functor.associator (mappingChains (A := A) R) Abelian.DoldKan.Γ Abelian.DoldKan.N ≪≫
    isoWhiskerLeft (mappingChains (A := A) R)
      (Abelian.DoldKan.equivalence (A := ModuleCat.{v} R)).counitIso ≪≫
    Functor.rightUnitor _

/-- Normalized homology in degree n computes cohomology in degree −n
of the original linear mapping complex. -/
noncomputable def simplicialMappingHomologyIso (F G : CochainComplex A ℤ) (n : ℕ) :
    (Abelian.DoldKan.N.obj ((simplicialMapping R).obj (Opposite.op F, G))).homology n ≅
      (linearHomComplex R F G).homology (-(n : ℤ)) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (down ℕ) n).mapIso
    ((simplicialMappingNormalization R).app (Opposite.op F, G)) ≪≫
  goodTruncationHomologyIso (linearHomComplex R F G) n

variable (k : Type u) [Field k]

/-- Boundedness concerns the actual terms, with no dimension restriction. -/
def boundedFieldComplex : ObjectProperty (CochainComplex (ModuleCat.{u} k) ℤ) :=
  fun K => ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → Limits.IsZero (K.X i)

/-- Restriction to bounded complexes of vector spaces in both variables. -/
noncomputable def boundedFieldSimplicialMapping :
    ((boundedFieldComplex k).FullSubcategory)ᵒᵖ × (boundedFieldComplex k).FullSubcategory ⥤
      SimplicialObject (ModuleCat.{u} k) :=
  (boundedFieldComplex k).ι.op.prod (boundedFieldComplex k).ι ⋙ simplicialMapping k

/-- The same normalization comparison on the bounded full subcategory. -/
noncomputable def boundedFieldSimplicialMappingNormalization :
    boundedFieldSimplicialMapping k ⋙ Abelian.DoldKan.N ≅
      (boundedFieldComplex k).ι.op.prod (boundedFieldComplex k).ι ⋙ mappingChains k :=
  isoWhiskerLeft ((boundedFieldComplex k).ι.op.prod (boundedFieldComplex k).ι)
    (simplicialMappingNormalization k)

end GLCFoundations
