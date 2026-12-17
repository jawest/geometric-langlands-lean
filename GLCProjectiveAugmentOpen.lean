import GLCProjectiveCohomologyGlue

/-! The open direct image of a restriction, written on sections as W ↦ F(W ∩ U). -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

theorem res_injective (F : Ab X) (e : U ≤ V) (h : V ≤ U) :
    Function.Injective (res F e) := by
  intro a b he
  have hh := congrArg (res F h) he
  rw [res_res, res_res] at hh
  change F.val.map (𝟙 (op V)) a = F.val.map (𝟙 (op V)) b at hh
  rw [F.val.map_id] at hh
  exact hh

def cut (U : Opens X) (F : Ab X) : Ab X where
  val := (Monotone.functor (show Monotone (fun W : Opens X => W ⊓ U) from
    fun _ _ e => inf_le_inf_right U e)).op ⋙ F.val
  cond := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι D s hs
    let E := fun i => D i ⊓ U
    have h : TopCat.Presheaf.IsCompatible F.val E s := by
      intro i j
      let e : (D i ⊓ U) ⊓ (D j ⊓ U) ≤ (D i ⊓ D j) ⊓ U :=
        le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      have a := congrArg (res F e) (hs i j)
      change res F e (res F _ (s i)) = res F e (res F _ (s j)) at a
      rw [res_res, res_res] at a
      exact a
    exact TopCat.Sheaf.existsUnique_gluing' F E (iSup D ⊓ U)
      (fun i => homOfLE (inf_le_inf_right U (le_iSup D i))) (by rw [iSup_inf_eq])
      s h

def restrict (F : Ab X) (U : Opens X) : F ⟶ cut U F :=
  ⟨{ app := fun _ => res F inf_le_left
     naturality := by
       intro A B i
       apply ConcreteCategory.hom_ext
       intro x
       exact (res_res F inf_le_left i.unop.le x).trans
         (res_res F (inf_le_inf_right U i.unop.le) inf_le_left x).symm }⟩

def cutMap (U : Opens X) (f : F ⟶ G) : cut U F ⟶ cut U G :=
  ⟨whiskerLeft (Monotone.functor (show Monotone (fun W : Opens X => W ⊓ U) from
    fun _ _ e => inf_le_inf_right U e)).op f.val⟩

end
end GLC1.ProjectiveLine.Cartier.Augmentation
