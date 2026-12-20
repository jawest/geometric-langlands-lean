import GLCLiftWindowPrism
import GLCLiftWindowReduction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}

namespace Signed
open CochainComplex

open Sign

theorem noBirth : ¬ Nonempty (Birth labels) := by
  rintro ⟨b⟩
  let j : labels.obj point := ⟨∅,Finset.mem_singleton_self _⟩
  have h (z : Sign) : b.reach point j ≫ loop point z = b.reach point j := b.law _ _
  have e : plus = minus := congrArg Prod.snd ((h plus).trans (h minus).symm)
  cases e

theorem noSequence (c : ℕ → Index) : ¬ ∀ x, ∃ n, Nonempty (x ⟶ c n) := by
  apply mt _ (FiniteSupport.no_countable_cofinal (fun n => (c n).1))
  intro h s
  obtain ⟨n,⟨f⟩⟩ := h (s,.star)
  exact ⟨n,leOfHom f.1⟩

theorem signed_pair :
    loop point plus ≠ loop point minus ∧
    loop point plus ≫ loop point minus = loop point minus ≫ loop point minus ∧
    thick.map (loop point plus) ≠ thick.map (loop point minus) ∧
    (graded thick).map (loop point plus) = (graded thick).map (loop point minus) := by
  refine ⟨fun e => ?_,rfl,fun e => ?_,by rw [invisible,invisible]⟩
  · have b : plus = minus := congrArg Prod.snd e
    cases b
  apply diagonal _ (𝟙 _) (by rw [e])
  infer_instance

variable {T : Ch ℚ}

theorem graded_preserved (p : PerfectNerve.Good T) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces T) (canonical (graded thick))) :=
  anyCone ((compare classes classes_quasi).mp (split (L:=labels) (F:=F) p))
    (Windows.coherent_colimit _)

theorem regression (p : PerfectNerve.Good T) :
    (∀ a : graded thick ⟶ thick, ¬ QuasiIso (a.app point)) ∧
    (∀ x, QuasiIso (reduce.app x)) ∧
    IsColimitVertex _ (canonical thick) ∧
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces T) (canonical thick)) :=
  ⟨obstructed,reduce_quasi,Windows.coherent_colimit _,
    (mapped_iff reduce reduce_quasi).mpr (graded_preserved p)⟩

end Signed

end GLCFoundations.LiftWindow
