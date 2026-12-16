import GLCSquareTotalIso
import GLCDgConeContractibility
import GLCFieldDgLocalization

/-! # Simultaneous invertibility of the two maps defined by a homotopy -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SquareTotal
open FiberCone
open ConeRotation (pair pair_π pair_trace detect)
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {X W Y : CochainComplex A ℤ}

theorem zero_iso {C : Type v} [Category.{u} C] {X Y : C} (e : X ≅ Y) :
    IsZero X ↔ IsZero Y := ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

variable [HasBinaryBiproducts A] [HasZeroObject A]
local notation "Q" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

omit [HasBinaryBiproducts A] [HasZeroObject A] in
theorem zero_shift (X : CochainComplex A ℤ) :
    IsZero ((Q).obj (X⟦(-1 : ℤ)⟧)) ↔ IsZero ((Q).obj X) := by
  apply (zero_iso (((Q).commShiftIso (-1 : ℤ)).app X)).trans
  let F := CategoryTheory.shiftFunctor (HomotopyCategory A (ComplexShape.up ℤ)) (-1 : ℤ)
  change IsZero (F.obj ((Q).obj X)) ↔ _
  rw [IsZero.iff_id_eq_zero,IsZero.iff_id_eq_zero,← F.map_id,← F.map_zero]
  exact ⟨fun e => F.map_injective e,fun e => congrArg F.map e⟩

theorem zero_cone (f : X ⟶ Y) :
    IsZero ((Q).obj (mappingCone f)) ↔ IsIso ((Q).map f) :=
  (HomotopyCategory.isZero_quotient_obj_iff _).trans (cone_contractible_iff_isIso_quotient_map f)

variable (a : X ⟶ W) (b : W ⟶ Y) (s : W ⟶ W) (hs : s ≫ s = 𝟙 W)
  (H : Cochain X Y (-1)) (h : δ (-1) 0 H = Cochain.ofHom (a ≫ s ≫ b))
local notation "U" => outMap a b s H h
local notation "V" => inMap a b s H h

include hs in
theorem iso_iff : IsIso ((Q).map U) ↔ IsIso ((Q).map V) := by
  rw [← zero_cone,← zero_cone]
  exact ((zero_iso ((Q).mapIso (totalIso a b s hs H h))).trans (zero_shift _)).symm

variable {k : Type u} [Field k]
  {E F G : CochainComplex (ModuleCat.{u} k) ℤ}

theorem quasi_iff (f : E ⟶ G) : QuasiIso f ↔
    IsIso ((HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map f) := by
  refine ⟨fun _ => fieldQuasiIso_homotopyCategory_isIso f, fun h' => ?_⟩
  exact inferInstanceAs (QuasiIso (homotopyEquivOfIsIsoQuotientMap f h').hom)

theorem quasi_total (p : E ⟶ F) (q : F ⟶ G) (r : F ⟶ F) (hr : r ≫ r = 𝟙 F)
    (w : Cochain E G (-1)) (hw : δ (-1) 0 w = Cochain.ofHom (p ≫ r ≫ q)) :
    QuasiIso (outMap p q r w hw) ↔ QuasiIso (inMap p q r w hw) := by
  rw [quasi_iff,quasi_iff]
  exact iso_iff p q r hr w hw

end GLCFoundations.SquareTotal
