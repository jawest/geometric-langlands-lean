import GLCProjectiveKLineChange
import GLCProjectiveEffectiveHorizontal

/-! Changing the actual form target is reversible. Both the scalar frame and the target can change while preserving connections and horizontal squares. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
namespace GLC1.ProjectiveLine.KLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KUniversal Cohomology
variable {k : Type u} [Field k]
local notation "Z" => space k
local notation "S₀" => sectionsForms (base k)

variable {M N P Q F G : (space k).Modules}

def move (e : N ≅ F) (d : underlying M ⟶ underlying N) : underlying M ⟶ underlying F :=
  d ≫ forgetMap e.hom

theorem undo (e : N ≅ F) (d : underlying M ⟶ underlying N) :
    move e.symm (move e d) = d := by
  unfold move forgetMap
  rw [Category.assoc, ← Functor.map_comp, Iso.symm_hom, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

theorem change_target (e : N ≅ F) (d : underlying M ⟶ underlying N) :
    Connection (differential k) (move e d) ↔ Connection (signedD k) d := by
  rw [← intrinsic_iff (d := d)]
  constructor
  · apply KLine.recover _ (Iso.refl M) e
    rw [Iso.refl_hom, forgetMap, forgetMap, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  · apply KLine.recover _ (Iso.refl M) e.symm
    change move e.symm (move e d) = _
    rw [undo, Iso.refl_hom, forgetMap, CategoryTheory.Functor.map_id, Category.id_comp]

def transportEquiv (M : (space k).Modules) (e : N ≅ F) :
    {d : underlying M ⟶ underlying N // Connection (signedD k) d} ≃
    {d : underlying M ⟶ underlying F // Connection (differential k) d} where
  toFun d := ⟨move e d.1, (change_target e d.1).mpr d.2⟩
  invFun d := ⟨move e.symm d.1, (change_target e _).mp (by
    rw [show move e (move e.symm d.1) = d.1 from undo e.symm d.1]
    exact d.2)⟩
  left_inv d := Subtype.ext (undo e d.1)
  right_inv d := Subtype.ext (undo e.symm d.1)

theorem horizontal_iff (e : N ≅ F) (t : Q ≅ G) (d : underlying M ⟶ underlying N)
    (d' : underlying P ⟶ underlying Q) (a : M ⟶ P) (c : N ⟶ Q) :
    move e d ≫ forgetMap (e.inv ≫ c ≫ t.hom) = forgetMap a ≫ move t d' ↔
      d ≫ forgetMap c = forgetMap a ≫ d' := by
  let H := SheafOfModules.toSheaf (space k).ringCatSheaf
  unfold move forgetMap
  rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id_assoc,
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact (cancel_mono (H.map t.hom))

variable {b : Bool} (x : Line k .geometric b)

theorem intrinsic_connection : Connection (differential k) (DualForms.connectionK x) :=
  (change_target (DualForms.comparison x) (nabla x)).mpr (signed_connection x)

theorem gauge {y : Line k .geometric b} (f : x ⟶ y) :
    DualForms.connectionK x ≫ forgetMap ((DualForms.comparison x).inv ≫ onForms f ≫
      (DualForms.comparison y).hom) = forgetMap (onLine f) ≫ DualForms.connectionK y :=
  (horizontal_iff (DualForms.comparison x) (DualForms.comparison y) (nabla x) (nabla y) (onLine f) (onForms f)).mpr (naturality f)

end
end GLC1.ProjectiveLine.KLine
