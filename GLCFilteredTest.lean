import GLCFilteredSupport
import GLCFilteredNormalized
import GLCFilteredBoundary
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

namespace Test
open Rational
local instance filtered : IsFiltered Shape where
  nonempty := ⟨.star⟩
  cocone_objs _ _ := ⟨.star,false,false,trivial⟩
  cocone_maps := by
    intro i j f g
    exact ⟨.star,false,by cases f <;> cases g <;> rfl⟩

local instance countable : Countable (Ar Shape) := by
  letI : Countable Shape := ⟨fun _ => 0,
    by intro a b _;cases a;cases b;rfl⟩
  letI (i j : Shape) : Countable (i ⟶ j) := inferInstanceAs (Countable Bool)
  unfold Ar
  infer_instance

abbrev P := action projection idempotent
abbrev c (x : Fin 3 → ℚ) := (Rational.H 3).inv.hom x
abbrev lost := c ![0,0,1]
abbrev kept := c ![1,0,0]
abbrev send := homologyMap (leg P .star) 0

theorem effect (x : Fin 3 → ℚ) :
    (homologyMap (P.map e) 0).hom (c x) = c ![x 0,x 1,0] := by
  have v : homologyMap (P.map e) 0 ≫ (Rational.H 3).hom =
      (Rational.H 3).hom ≫ take ≫ pad :=
    singleObjHomologySelfIso_hom_naturality _ _ (take ≫ pad)
  have r : (Rational.H 3).inv ≫ homologyMap (P.map e) 0 =
      (take ≫ pad) ≫ (Rational.H 3).inv := by
    apply (cancel_mono (Rational.H 3).hom).mp
    rw [assoc,v,Iso.inv_hom_id_assoc,assoc,Iso.inv_hom_id,comp_id]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) r

theorem nonzero {x : Fin 3 → ℚ} (i : Fin 3) (h : x i ≠ 0) : c x ≠ 0 := by
  intro g
  have r : x = 0 := (ModuleCat.mono_iff_injective (Rational.H 3).inv).mp
    inferInstance (g.trans (map_zero _).symm)
  exact h (congrFun r i)

theorem different : (homologyMap (P.map (𝟙 Shape.star)) 0).hom lost ≠
    (homologyMap (P.map e) 0).hom lost := by
  rw [P.map_id,homologyMap_id,effect]
  exact (nonzero (x := ![0,0,1]) 2 one_ne_zero) ∘
    (fun h => h.trans (show c ![0,0,0] = 0 by
      rw [show (![0,0,0] : Fin 3 → ℚ) = 0 by funext i;fin_cases i <;> rfl]
      exact map_zero _))

theorem killed : send.hom lost = 0 := by
  apply (dies P 0 (i := .star) lost).mpr
  refine ⟨.star,e,?_⟩
  rw [effect]
  change c ![0,0,0] = 0
  rw [show (![0,0,0] : Fin 3 → ℚ) = 0 by funext i;fin_cases i <;> rfl]
  exact map_zero _

theorem survives : send.hom kept ≠ 0 := by
  intro h
  obtain ⟨j,g,r⟩ := (dies P 0 (i := .star) kept).mp h
  have t : kept ≠ 0 := nonzero 0 one_ne_zero
  cases j
  cases g
  · change (homologyMap (P.map e) 0).hom kept = 0 at r
    rw [effect] at r
    exact t r
  change (homologyMap (P.map (𝟙 Shape.star)) 0).hom kept = 0 at r
  rw [P.map_id,homologyMap_id] at r
  exact t r

theorem regression :
    e ≠ 𝟙 Shape.star ∧ e ≫ e = 𝟙 Shape.star ≫ e ∧
    (homologyMap (P.map (𝟙 Shape.star)) 0).hom lost ≠
      (homologyMap (P.map e) 0).hom lost ∧
    send.hom lost = 0 ∧ send.hom kept ≠ 0 ∧
    IsColimitVertex (nerveDiagram P) (canonical P) :=
  ⟨distinct,rfl,different,killed,survives,coherent P⟩
end Test

end GLCFoundations.FilteredField
