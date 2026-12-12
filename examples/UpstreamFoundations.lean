import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
An optional compatibility probe for the Mathlib APIs recorded in REUSE.md.
This file uses actual upstream definitions, with no additional dependency.
It does not put a composition law on the simplicial objects or upgrade
ordinary Ind or sheaves of modules to their derived analogues.
-/
namespace GLCReuseProbe

open CategoryTheory

/-- The nonpositive good truncation, reindexed homologically, followed by the
existing inverse to normalization. -/
noncomputable def truncatedDoldKan (A : Type*) [Category A] [Abelian A] :
    CochainComplex A ℤ ⥤ SimplicialObject A :=
  ComplexShape.embeddingDownNat.truncLE'Functor A ⋙ CategoryTheory.Abelian.DoldKan.Γ

#check CategoryTheory.Ind.leftExactFunctorEquivalence
#check AlgebraicGeometry.Scheme.Modules

#print axioms CategoryTheory.Abelian.DoldKan.equivalence
#print axioms CategoryTheory.Ind.leftExactFunctorEquivalence
#print axioms truncatedDoldKan

end GLCReuseProbe
