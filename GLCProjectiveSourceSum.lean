import GLCProjectiveSourcePush
import GLCProjectiveAugmentResolution

/-! Additive comparison for the chart pair and for the two summands in total degree one. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (E : C ⥤ D) [E.Additive] (A B : C)

def sumIso : E.obj (A ⊞ B) ≅ E.obj A ⊞ E.obj B where
  hom := biprod.lift (E.map biprod.fst) (E.map biprod.snd)
  inv := biprod.desc (E.map biprod.inl) (E.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← E.map_comp, ← E.map_comp, ← E.map_add, biprod.total, E.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← E.map_comp]

theorem sum_fst : (sumIso E A B).hom ≫ biprod.fst = E.map biprod.fst :=
  biprod.lift_fst _ _

theorem sum_snd : (sumIso E A B).hom ≫ biprod.snd = E.map biprod.snd :=
  biprod.lift_snd _ _

theorem sum_inr : E.map (biprod.inr : B ⟶ A ⊞ B) ≫ (sumIso E A B).hom = biprod.inr := by
  apply biprod.hom_ext <;> simp [sum_fst, sum_snd, ← E.map_comp]

end
end GLC1.ProjectiveLine.Cartier.Original
