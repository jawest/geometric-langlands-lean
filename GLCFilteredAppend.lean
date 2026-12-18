import GLCFilteredClasses
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

variable {C : Type v} [Category.{u} C]

structure Patch (C : Type v) [Category.{u} C] (n : ℕ) where
  base : ComposableArrows C n
  tip : C
  toTip : ∀ i, base.obj i ⟶ tip
  law : ∀ i j (g : i ⟶ j), base.map g ≫ toTip j = toTip i

namespace Patch
variable (p : Patch C n)
abbrev node (i : Idx (n+1)) : C :=
  if h : i.val < n+1 then p.base.obj ⟨i.val,h⟩ else p.tip

theorem old {i : Idx (n+1)} (a : i.val < n+1) :
    p.node i = p.base.obj ⟨i.val,a⟩ := dif_pos a
theorem last {i : Idx (n+1)} (a : ¬ i.val < n+1) : p.node i = p.tip := dif_neg a

def extend {i j : Idx (n+1)} (f : i ⟶ j) : p.node i ⟶ p.node j :=
  if b : j.val < n+1 then
    let a := lt_of_le_of_lt (show i.val ≤ j.val from leOfHom f) b
    eqToHom (p.old a) ≫
      p.base.map (homOfLE (show (⟨i.val,a⟩ : Idx n) ≤ ⟨j.val,b⟩ from leOfHom f)) ≫
      eqToHom (p.old b).symm
  else
    (if a : i.val < n+1 then eqToHom (p.old a) ≫ p.toTip ⟨i.val,a⟩
     else eqToHom (p.last a)) ≫ eqToHom (p.last b).symm

def word : ComposableArrows C (n+1) where
  obj := p.node
  map := p.extend
  map_id i := by
    by_cases h : i.val < n+1
    · simp only [extend,dif_pos h]
      rw [show (homOfLE (le_refl (⟨i.val,h⟩ : Idx n))) = 𝟙 _ by rfl,
        p.base.map_id,id_comp,eqToHom_trans,eqToHom_refl]
    simp only [extend,dif_neg h,eqToHom_trans,eqToHom_refl]
  map_comp {i j l} f g := by
    have a : i.val ≤ j.val := leOfHom f
    have b : j.val ≤ l.val := leOfHom g
    by_cases z : l.val < n+1
    · have y := lt_of_le_of_lt b z
      simp only [extend,dif_pos z,dif_pos y,assoc,eqToHom_trans_assoc,eqToHom_refl,id_comp,
        ← Functor.map_comp_assoc]
      rfl
    by_cases y : j.val < n+1
    · have x := lt_of_le_of_lt a y
      simp only [extend,dif_neg z,dif_pos y,dif_pos x,assoc,eqToHom_trans_assoc,
        eqToHom_refl,id_comp]
      rw [← assoc (p.base.map _),p.law]
    simp only [extend,dif_neg z,dif_neg y,assoc,eqToHom_trans,eqToHom_refl,id_comp,comp_id]

end Patch

end GLCFoundations.FilteredField
