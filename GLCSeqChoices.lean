import GLCSeqTracks
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

open PathExtension EndpointPath

/-- Strict fiber over the signed telescope cocone. It remembers the
entire extension of the mixed simplices to the full diagram. -/
abbrev extensions := Cylinder.fiber (forget D) (cocone (stepMap D))

def center : 𝟙_ SSet.{u+1} ⟶ (extensions D : SSet) :=
  Cylinder.inside (Assembly.constant _ (chosen D)) (fun t _ =>
    (point_map (forget D) (chosen D) t).trans
      (congrArg (fun z => Cylinder.point z t) (chosen_restrict D)))

theorem center_vertex : ((center D).app (op ⦋0⦌) PUnit.unit).val = chosen D :=
  point_zero (chosen D)

theorem lift_universal (v : (extensions D : SSet) _⦋0⦌) : IsColimitVertex D v.val :=
  all_lifts D v.val (v.property.trans (point_zero _))

/-- The choices of higher coherence contract to the chosen lift while
all mixed spine simplices remain prescribed. -/
theorem contraction :
    let A := (extensions D : SSet)
    ∃ H : A ⊗ I ⟶ A, endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit A ≫ center D ∧
      endpoint _ 1 ≫ H = 𝟙 _ := by
  let A := (extensions D : SSet)
  let z := cocone (stepMap D)
  let r := (extensions D).ι
  let a : Fin 2 → (A ⟶ under D) :=
    Fin.cases (ChosenFiniteProducts.toUnit A ≫ center D ≫ r) (fun _ => r)
  have e (j : Fin 2) : a j ≫ forget D = endpoint _ j ≫ Assembly.constant (A ⊗ I) z := by
    apply NatTrans.ext
    funext t x
    fin_cases j
    · exact ((center D).app t PUnit.unit).property
    exact x.property
  obtain ⟨H,p,h⟩ := (covers D).cylinder _ a e
  have in_fiber : ∀ t x, (forget D).app t (H.app t x) = Cylinder.point z t :=
    fun t x => congrFun (NatTrans.congr_app p t) x
  refine ⟨Cylinder.inside H in_fiber,?_,?_⟩
  · apply NatTrans.ext
    funext t x
    exact Subtype.ext (congrFun (NatTrans.congr_app (h 0) t) x)
  apply NatTrans.ext
  funext t x
  exact Subtype.ext (congrFun (NatTrans.congr_app (h 1) t) x)

theorem choices_contractible : Reflection.contracts (extensions D : SSet) :=
  ⟨center D,contraction D⟩

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
