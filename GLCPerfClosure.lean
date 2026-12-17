import GLCPerfCohomology

/-! # Closure under the signed and shifted chain constructions -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve
variable {k : Type u} [Field k]
local notation "V" => ModuleCat k
local notation "Ch" => SquareTotal.Ch k
open CochainComplex HomologicalComplex Preadditive
open scoped ZeroObject
variable {A B C : CochainComplex (ModuleCat.{u} k) ℤ}

theorem zero : Good (0 : Ch) := by
  apply boundedFiniteFieldCohomology
  have h (i : ℤ) : IsZero ((0 : Ch).X i) := (eval V _ i).map_isZero (isZero_zero _)
  refine ⟨fun i => ?_,0,0,fun i _ => h i⟩
  letI := small (h i)
  infer_instance

theorem shifted (a : Good A) (j : ℤ) : Good (A⟦j⟧) :=
  (boundedFiniteFieldGrading_congr (fun i =>
    ((homologyFunctor V (ComplexShape.up ℤ) 0).shiftIso j i _ rfl).app A)).mpr (translate a j)

theorem pair (a : Good A) (b : Good B) [HasBinaryBiproduct A B] : Good (A ⊞ B) := by
  let D : ShortComplex (CochainComplex V ℤ) :=
    ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd
  let H := homologyFunctor V (ComplexShape.up ℤ)
  apply bounded (fun i => D.map (H i)) _ a b
  intro i
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro y e
  refine ⟨((H i).map biprod.fst).hom y,?_⟩
  have t := congrArg (fun f : A ⊞ B ⟶ A ⊞ B => (H i).map f) (biprod.total (X := A) (Y := B))
  simp only [Functor.map_add,Functor.map_comp] at t
  have t := t.trans ((H i).map_id _)
  have r := congrArg (fun f => ModuleCat.Hom.hom f y) t
  change ((H i).map biprod.inl).hom (((H i).map biprod.fst).hom y) +
    ((H i).map biprod.inr).hom (((H i).map biprod.snd).hom y) = y at r
  change ((H i).map (biprod.snd : A ⊞ B ⟶ B)).hom y = 0 at e
  rw [e,map_zero,add_zero] at r
  exact r

def segment {D : ShortComplex V} (_ : D.Exact) := D
theorem exact_segment {D : ShortComplex V} (h : D.Exact) : (segment h).Exact := h

theorem cone (f : A ⟶ B) (a : Good A) (b : Good B) : Good (mappingCone f) := by
  let H := HomotopyCategory.homologyFunctor V (ComplexShape.up ℤ) 0
  let t := HomotopyCategory.mappingCone_triangleh_distinguished f
  let e (i : ℤ) := H.homologySequence_exact₃ _ t i (1+i) (by omega)
  let z (A : Ch) (i : ℤ) := (HomotopyCategory.homologyFunctorFactors V _ i).app A
  apply (boundedFiniteFieldGrading_congr (z (mappingCone f))).mp
  apply bounded (fun i => segment (e i)) (fun i => exact_segment (e i))
  · exact (boundedFiniteFieldGrading_congr (z B)).mpr b
  exact translate ((boundedFiniteFieldGrading_congr (z A)).mpr a) 1

theorem span (f : A ⟶ B) (g : A ⟶ C) (a : Good A) (b : Good B) (c : Good C) :
    Good (mappingCone (SignedSpan.signed f g)) := cone _ a (pair b c)

theorem cospan (f : B ⟶ A) (g : C ⟶ A) (a : Good A) (b : Good B) (c : Good C) :
    Good (FiberCone.obj (SignedCospan.signed f g)) := shifted (cone _ (pair b c) a) _

end GLCFoundations.PerfectNerve
