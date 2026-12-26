import GLCAmitsurInvertInverse
import GLCAmitsurChangeTest
import GLCAmitsurUnsplitTest

/-! The integral comparison acts by three in degree zero. Its two
composite edges have positive boundary two in the embedded coordinate.
The reversed edge gives the opposite sign. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurInvert
variable {A : Type u} [CommRing A]
open GLCAmitsurOrdinary CochainComplex.HomComplex

open GLCAmitsurUnsplit (E L upperL lowerL projL)
open GLCAmitsurEfface (cover integral_flat)
open GLCAmitsurChangeTest (triple witness three quasi not_iso)
open GLCAmitsurRoofTest (line twice)
open HomologicalComplex
attribute [local instance] upperL lowerL integral_flat quasi

abbrev C := model ℤ cover
abbrev x := GLCAmitsurOrdinary.represented cover E E triple

theorem genuine : QuasiIso triple ∧ ¬ IsIso triple := ⟨quasi,not_iso⟩

theorem over_quotient : triple ≫ denominator twice = denominator twice := by
  have z := (quotientObject twice).isZero_of_isStrictlyGE 1 0 (by decide)
  apply from_double_hom_ext
  · exact z.eq_of_tgt _ _
  · let t := witness.compRightId (denominator twice)
    have e := t.comm 1
    rw [dNext_eq t.hom (show (ComplexShape.up ℤ).Rel 1 2 by decide),prevD_eq t.hom r01,
      z.eq_of_tgt (t.hom 1 0) 0,
      (L.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_src (t.hom 2 1) 0,
      Limits.comp_zero,Limits.zero_comp,zero_add,zero_add] at e
    exact e

def automatic : Inverse C L L x := invert cover E E 1 projL 1 projL triple

def first : Homotopy (triple ≫ 𝟙 L) (𝟙 L) := by rw [Category.comp_id]; exact witness
def second : Homotopy (𝟙 L ≫ triple) (𝟙 L) := by rw [Category.id_comp]; exact witness

def chosen : Inverse C L L x :=
  ofTracks cover E E triple (𝟙 L) first second

theorem actual_inverse : chosen.back = identitySimplex C L 0 := unit cover E

abbrev signedMap := (((strictDG ℤ cover).map E E).f (-1)).hom

theorem reflects : Function.Injective signedMap := by
  intro a b h
  apply GLCAmitsurDG.faithful L L (-1)
  exact GLCAmitsurEfface.word_injective (X := portion L) (Y := portion L)
    (B := cover) (-1) h

def evaluate (z : Cochain L L (-1)) : ℤ :=
  ((e₀ twice).inv ≫ (δ (-1) 0 z).v 0 0 (by decide) ≫ (e₀ twice).hom).hom (1:ℤ)

theorem plus (h : Homotopy triple (𝟙 L)) : evaluate (Cochain.ofHomotopy h) = 2 := by
  rw [evaluate,δ_ofHomotopy,← Cochain.ofHom_sub,Cochain.ofHom_v,
    sub_f_apply,id_f,Preadditive.sub_comp,Preadditive.comp_sub,three,Category.id_comp,
    Iso.inv_hom_id,add_sub_cancel_left]
  rfl

theorem minus (h : Homotopy (𝟙 L) triple) : evaluate (Cochain.ofHomotopy h) = -2 := by
  rw [evaluate,δ_ofHomotopy,← Cochain.ofHom_sub,Cochain.ofHom_v,
    sub_f_apply,id_f,Preadditive.sub_comp,Preadditive.comp_sub,three,Category.id_comp,
    Iso.inv_hom_id,sub_add_cancel_left]
  rfl

def score (t : (space C L L) _⦋1⦌) : ℤ :=
  evaluate (Function.invFun signedMap ((topRead C L L 1).hom t))

theorem score_path {f g : L ⟶ L} (h : Homotopy f g) :
    score (path cover E E h) = evaluate (Cochain.ofHomotopy h) :=
  congrArg evaluate ((congrArg (Function.invFun signedMap) (path_read cover E E h)).trans
    (Function.leftInverse_invFun reflects _))

theorem left_score : score chosen.left = 2 := by
  refine (score_path first).trans ?_
  generalize first = h
  revert h
  rw [Category.comp_id]
  exact fun h => plus h

theorem right_score : score chosen.right = 2 := by
  refine (score_path second).trans ?_
  generalize second = h
  revert h
  rw [Category.id_comp]
  exact fun h => plus h

theorem reverse_score : score (path cover E E witness.symm) = -2 :=
  (score_path witness.symm).trans (minus witness.symm)

theorem opposite : chosen.left ≠ path cover E E witness.symm := by
  intro e
  have := (left_score.symm.trans (congrArg score e)).trans reverse_score
  omega

theorem nondegenerate (y : V C L L) : chosen.left ≠ ((space C L L).σ 0).hom y := by
  intro e
  have a := left_score
  rw [e,score,topRead_degenerate,← map_zero signedMap,Function.leftInverse_invFun reflects] at a
  change evaluate (0 : Cochain L L (-1)) = 2 at a
  have h : evaluate 0 = 0 := by simp [evaluate]
  omega

end GLCAmitsurInvert
