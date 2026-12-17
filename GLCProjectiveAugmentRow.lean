import GLCProjectiveAugmentOpen

/-! The functorial two-open row and its alternating sign. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

def narrow (F : Ab X) (e : V ≤ U) : cut U F ⟶ cut V F :=
  ⟨{ app := fun W => res F (inf_le_inf_left W.unop e)
     naturality := by
       intro A B i
       apply ConcreteCategory.hom_ext
       intro x
       exact (res_res F (inf_le_inf_left _ e) (inf_le_inf_right U i.unop.le) x).trans
         (res_res F (inf_le_inf_right V i.unop.le) (inf_le_inf_left _ e) x).symm }⟩

theorem restrict_narrow (F : Ab X) (e : V ≤ U) :
    restrict F U ≫ narrow F e = restrict F V := by
  ext W x
  exact res_res F (inf_le_inf_left W.unop e) inf_le_left x

theorem restrict_map (f : F ⟶ G) (U : Opens X) :
    f ≫ restrict G U = restrict F U ≫ cutMap U f := by
  ext W x
  exact natural f (show W.unop ⊓ U ≤ W.unop from inf_le_left) x

theorem narrow_map (f : F ⟶ G) (e : V ≤ U) :
    cutMap U f ≫ narrow G e = narrow F e ≫ cutMap V f := by
  ext W x
  exact natural f (inf_le_inf_left W.unop e) x

variable (U V)
def row (F : Ab X) : ShortComplex (Ab X) := ShortComplex.mk
  (biprod.lift (restrict F U) (restrict F V))
  (biprod.fst ≫ narrow F (show U ⊓ V ≤ U from inf_le_left) -
    biprod.snd ≫ narrow F inf_le_right)
  (by simp [Preadditive.comp_sub, restrict_narrow])

def rows (f : F ⟶ G) : row U V F ⟶ row U V G where
  τ₁ := f
  τ₂ := biprod.map (cutMap U f) (cutMap V f)
  τ₃ := cutMap (U ⊓ V) f
  comm₁₂ := by
    apply biprod.hom_ext <;> simp [row, restrict_map]
  comm₂₃ := by simp [row, Preadditive.comp_sub, Preadditive.sub_comp, narrow_map]

end
end GLC1.ProjectiveLine.Cartier.Augmentation
