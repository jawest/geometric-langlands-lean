import GLCProjectiveRGammaLocal
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-! The pointwise left Kan extension along the unbounded derived localization at an object admitting a nonnegative injective model. The diagram ranges over ALL complexes mapping to that object in the derived category. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open CochainComplex
variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ}

universe w
open DerivedCategory
variable [HasDerivedCategory.{w} C] {D : Type*} [Category D] [L.IsStrictlyGE 0]
    (F : CochainComplex C ℤ ⥤ D)
    (hf : ∀ {A B} (f g : A ⟶ B), Homotopy f g → F.map f = F.map g)
    (inj : ∀ i, Injective (L.X i))
    (u : K ⟶ L)
local notation "J" => CostructuredArrow Q (Q.obj K)

def representative (j : J) : j.left ⟶ L :=
  (lift_exists inj (j.hom ≫ Q.map u)).choose

theorem represents (j : J) :
    Q.map (representative inj u j) = j.hom ≫ Q.map u :=
  (lift_exists inj (j.hom ≫ Q.map u)).choose_spec

def point : Cocone (CostructuredArrow.proj Q (Q.obj K) ⋙ F) where
  pt := F.obj L
  ι :=
    { app := fun j => F.map (representative inj u j)
      naturality := by
        intro a b g
        change F.map g.left ≫ F.map _ = F.map _ ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        apply hf
        apply HomotopyCategory.homotopyOfEq
        apply lift_unique inj
        rw [Q.map_comp, represents, represents, ← Category.assoc, CostructuredArrow.w] }

theorem point_leg (j : J) (g : j.left ⟶ L) (e : Q.map g = j.hom ≫ Q.map u) :
    (point F hf inj u).ι.app j = F.map g :=
  hf _ _ (HomotopyCategory.homotopyOfEq _ _ (lift_unique inj _ _ ((represents inj u j).trans e.symm)))

theorem point_unit :
    (point F hf inj u).ι.app (CostructuredArrow.mk (𝟙 (Q.obj K))) = F.map u :=
  point_leg F hf inj u (CostructuredArrow.mk (𝟙 (Q.obj K))) u (Category.id_comp _).symm

variable [QuasiIso u]
def universal : IsColimit (point F hf inj u) where
  desc s := s.ι.app (CostructuredArrow.mk (inv (Q.map u)))
  fac s j := by
    let g : j ⟶ CostructuredArrow.mk (inv (Q.map u)) :=
      CostructuredArrow.homMk (representative inj u j) (by
        change Q.map (representative inj u j) ≫ inv (Q.map u) = _
        rw [represents, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    exact s.w g
  uniq s m h := by
    change F.obj L ⟶ s.pt at m
    have e := h (CostructuredArrow.mk (inv (Q.map u)))
    rw [point_leg F hf inj u _ (𝟙 L) (by
      change Q.map (𝟙 L) = inv (Q.map u) ≫ Q.map u
      rw [Q.map_id, IsIso.inv_hom_id])] at e
    exact ((F.map_id L =≫ m).trans (Category.id_comp m)).symm.trans e

end
end GLC1.ProjectiveLine.Cartier.RGamma
