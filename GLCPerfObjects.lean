import GLCPerfNerve

/-! # The essential object test uses cohomology, even on unbounded representatives -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve
variable {k : Type u} [Field k]
local notation "V" => ModuleCat k
local notation "Ch" => SquareTotal.Ch k
open SimplicialCategory Square
open scoped ZeroObject
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "N" => Square.FieldNerve k
variable {A B C : CochainComplex (ModuleCat.{u} k) ℤ}

theorem vertex_iff (A : Ch) :
    (∃ x : (nerve k) _⦋0⦌, (inclusion k).app _ x = StableSquare.vertex k A) ↔ Good A := by
  refine ⟨?_,fun h => ⟨object h,rfl⟩⟩
  rintro ⟨x,e⟩
  have t : eligible (atV ((inclusion k).app _ x) 0) := x.property 0
  have r : pt (0 : Fin 1) = 𝟙 _ := by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _
  rw [e,atV,r,op_id,FunctorToTypes.map_id_apply] at t
  exact t

def hom_iso (a : Good A) (b : Good B) :
    Right.space (object a) (object b) ≅
      Right.space (StableSquare.vertex k A) (StableSquare.vertex k B) :=
  embedding.maps _ _

theorem acyclic (h : A.Acyclic) : Good A := by
  refine ⟨fun i => ?_,0,0,fun i _ => (h i).isZero_homology⟩
  haveI := small (h i).isZero_homology
  infer_instance

open CochainComplex HomologicalComplex
namespace Rational

abbrev allDegrees := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)

theorem everywhere (i : ℤ) : ¬ IsZero (allDegrees.X i) := by
  intro h
  exact one_ne_zero (α := ℚ) ((small h).elim (1 : ℚ) (0 : ℚ))

/-- The split rational line in every degree is excluded. Its identity
cone still has nonzero terms in every degree, but belongs to the nerve. -/
theorem unbounded :
    ¬ Good allDegrees ∧ Good (mappingCone (𝟙 allDegrees)) ∧
      ∀ i, ¬ IsZero ((mappingCone (𝟙 allDegrees)).X i) := by
  refine ⟨?_,acyclic ((quasiIso_iff_mappingCone_acyclic (𝟙 allDegrees)).mp inferInstance),?_⟩
  · rintro ⟨_,l,r,t⟩
    exact everywhere (r+1) ((t (r+1) (by omega)).of_iso
      (zeroDifferentialHomologyIso (fun _ => ModuleCat.of ℚ ℚ) _).symm)
  intro i h
  apply everywhere i
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← mappingCone.inr_f_snd_v (𝟙 allDegrees) i]
  rw [h.eq_of_tgt (mappingCone.inr (𝟙 allDegrees) |>.f i) 0,zero_comp]

end Rational
end GLCFoundations.PerfectNerve
