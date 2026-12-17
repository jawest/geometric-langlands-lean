import GLCSumFiber
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)
variable (v : (full F) _⦋0⦌)
open Span.Under (pathFiber pairPath pathMap baseMap pairPath_base pairPath_run)

namespace Test
open ConeTrack (intoRight fromRight)
abbrev line := singleAt (ModuleCat.of ℚ ℚ) 0
abbrev lower := singleAt (ModuleCat.of ℚ ℚ) (-1)
abbrev seq (_ : ℕ) := line
abbrev K := rightMaps ℚ lower line
abbrev embed := intoRight ℚ line lower
abbrev moduleQ := fieldMappingSimplices ℚ
abbrev base : K _⦋0⦌ := embed.app _ (ULift.up (0 : moduleQ _⦋0⦌))
abbrev leg : Cell (point lower) line where
  val := base.val
  base := congrArg (fun z : (ambient ℚ) _⦋0⦌ => z.obj (pt (first 0))) base.property.1
  tail := by
    change (ambient ℚ).map (SimplexCategory.δ 0).op _ = _
    rw [show SimplexCategory.δ (0 : Fin 2) = Right.tip 0 from by ext i : 3;fin_cases i;rfl]
    exact base.property.2

abbrev vertex : (full seq) _⦋0⦌ := spread seq (point lower) (fun _ => leg)

theorem all_zero (j : ℕ) : legs seq vertex j = base := by
  apply Subtype.ext
  exact congrArg Cell.val (piece_spread seq (a := point lower) (fun _ => leg) j)

abbrev Loop := Moore.basedEdges moduleQ
abbrev pathAt (e : Loop) : K _⦋1⦌ := embed.app _ (ULift.up e.val)
abbrev tuplePath (e : Loop) : (tuple seq lower) _⦋1⦌ := fun _ => pathAt e

theorem ends (e : Loop) (i : Fin 2) :
    (tuple seq lower).δ i (tuplePath e) = legs seq vertex := by
  funext j
  refine Eq.trans ?_ (all_zero j).symm
  have h : (moduleQ.δ i).hom e.val = 0 := by
    fin_cases i
    · exact e.property.1
    exact e.property.2
  exact (congrFun (embed.naturality (SimplexCategory.δ i).op) (ULift.up e.val)).symm.trans
    (congrArg (fun y => embed.app _ (ULift.up y)) h)

theorem moving (e : Loop) (he : Moore.edgeClass moduleQ e = normalizedFieldMappingClass ℚ) :
    ¬ ∃ z, K.σ 0 z = pathAt e := by
  rintro ⟨z,h⟩
  have l : K.δ 0 (pathAt e) = base :=
    (congrFun (ends e 0) 0).trans (all_zero 0)
  have g : z = base :=
    (congrFun (K.δ_comp_σ_self (i := (0 : Fin 1))) z).symm.trans
      ((congrArg (K.δ 0) h).trans l)
  subst z
  have q : K.σ 0 base = embed.app _ (ULift.up (0 : moduleQ _⦋1⦌)) :=
    (congrFun (embed.naturality (SimplexCategory.σ 0).op)
      (ULift.up (0 : moduleQ _⦋0⦌))).symm.trans
      (congrArg (fun y => embed.app _ (ULift.up y)) (map_zero (moduleQ.σ 0).hom))
  have u := congrArg ((fromRight ℚ line lower).app (op ⦋1⦌)) (h.symm.trans q)
  unfold pathAt embed at u
  rw [ConeTrack.intoRight_apply,ConeTrack.intoRight_apply] at u
  have eq : e = 0 := Subtype.ext (congrArg ULift.down u)
  apply normalizedFieldMappingClass_ne_zero ℚ
  rw [← he,eq,map_zero]
end Test

end GLCFoundations.FieldStages.Weights.Sums
