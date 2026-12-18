import GLCFilteredAppend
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

namespace Patch
variable (p : Patch C n)

def pull (f : ⦋m⦌ ⟶ ⦋n⦌) : Patch C m where
  base := (nerve C).map f.op p.base
  tip := p.tip
  toTip i := p.toTip (val f i)
  law _ _ _ := p.law _ _ _

theorem first : (nerve C).map (Right.initial n).op p.word = p.base := by
  refine CategoryTheory.Functor.ext (fun i => p.old (i := i.castSucc) i.isLt) ?_
  intro i j g
  change p.extend (homOfLE (Fin.castSucc_le_castSucc_iff.mpr (leOfHom g))) = _
  rw [extend,dif_pos (show j.castSucc.val < n+1 from j.isLt)]
  rfl

theorem tip_eq : (nerve C).map (Right.tip n).op p.word = ComposableArrows.mk₀ p.tip :=
  ComposableArrows.ext₀ (p.last (i := Fin.last (n+1)) (lt_irrefl _))

theorem last_val (f : ⦋m⦌ ⟶ ⦋n⦌) :
    val (Right.extend f) (Fin.last (m+1)) = Fin.last (n+1) := Right.extend_tip f

theorem old_val (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Idx m) :
    val (Right.extend f) i.castSucc = (val f i).castSucc := Right.extend_old f i

theorem pull_obj (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Idx (m+1)) :
    (p.pull f).node i = p.node (val (Right.extend f) i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [last_val]
    exact ((p.pull f).last (lt_irrefl _)).trans (p.last (lt_irrefl _)).symm
  | cast i =>
    rw [old_val]
    exact ((p.pull f).old i.isLt).trans (p.old (i := (val f i).castSucc) (show (val f i).val < n+1 from (val f i).isLt)).symm

theorem pull_word (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (p.pull f).word = (nerve C).map (Right.extend f).op p.word := by
  refine CategoryTheory.Functor.ext (p.pull_obj f) ?_
  intro i j g
  change (p.pull f).extend g = eqToHom _ ≫ p.extend (homOfLE
    ((val (Right.extend f)).monotone (leOfHom g))) ≫ eqToHom _
  suffices ∀ (a b : Idx (n+1)) (u : a ⟶ b)
      (l : (p.pull f).node i = p.node a) (r : (p.pull f).node j = p.node b),
      val (Right.extend f) i = a → val (Right.extend f) j = b →
      (p.pull f).extend g = eqToHom l ≫ p.extend u ≫ eqToHom r.symm from
    this _ _ (homOfLE ((val (Right.extend f)).monotone (leOfHom g))) (p.pull_obj f i) (p.pull_obj f j) rfl rfl
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      simp only [last_val]
      rintro _ _ u l r rfl rfl
      have r : g = 𝟙 _ := Subsingleton.elim _ _
      subst g
      simp only [last_val,extend,dif_neg (lt_irrefl (n+1)),dif_neg (lt_irrefl (m+1)),
        Fin.val_last,assoc,eqToHom_trans]
    | cast i =>
      simp only [last_val,old_val]
      rintro _ _ u l r rfl rfl
      simp only [last_val,old_val,extend,Fin.val_last,Fin.coe_castSucc,
        dif_neg (lt_irrefl (n+1)),dif_neg (lt_irrefl (m+1)),dif_pos i.isLt,
        dif_pos (show (val f i).val < n+1 from (val f i).isLt),assoc,eqToHom_trans,eqToHom_trans_assoc,eqToHom_refl,id_comp,comp_id]
      rfl
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) (leOfHom g)).elim
    | cast i =>
      simp only [old_val]
      rintro _ _ u l r rfl rfl
      simp only [old_val,extend,Fin.coe_castSucc,dif_pos j.isLt,
        dif_pos (show (val f j).val < n+1 from (val f j).isLt),assoc,eqToHom_trans,eqToHom_trans_assoc,eqToHom_refl,id_comp,comp_id]
      rfl
end Patch

end GLCFoundations.FilteredField
