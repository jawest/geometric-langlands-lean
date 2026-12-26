import GLCDoldKanLoopNatural
import GLCAmitsurChangeSlots
import GLCAmitsurLoopDerived

/-! Naturality for arbitrary maps between two-term projective resolutions.
The source on the derived side is the actual good truncation, and the
comparison is an isomorphism for each specified quasi-isomorphism. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurRoof GLCAmitsurShift GLCAmitsurWord GLCAmitsurLoop
open DerivedCategory ComplexShape
attribute [local instance] HasDerivedCategory.standard
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurChange
variable {A : Type u} [CommRing A] {U V U' V' : ModuleCat.{u} A}
  {a : U ⟶ V} {b : U' ⟶ V'} (r : P a ⟶ P b) (T : ZCh A)

open GLCDoldKanLoop

variable {B : Type u} [CommRing B] [Algebra A B]
  [Projective U] [Projective V] [Projective U'] [Projective V'] [Mono a] [Mono b]
  (ε : B →ₗ[A] A) (hε : ε 1 = 1) (hT : IsZero (T.X (-1)))

omit [Projective U] [Projective V] [Projective U'] [Projective V'] in
theorem denominator_square :
    Q.map (CochainComplex.truncGEMap r 1) ≫ (denominatorIso b).inv =
      (denominatorIso a).inv ≫ Q.map r := by
  rw [← cancel_epi (denominatorIso a).hom, Iso.hom_inv_id_assoc, ← Category.assoc]
  have e : (denominatorIso a).hom ≫ Q.map (CochainComplex.truncGEMap r 1) =
      Q.map r ≫ (denominatorIso b).hom := by
    change Q.map (denominator a) ≫ _ = _ ≫ Q.map (denominator b)
    rw [← Q.map_comp, ← Q.map_comp, denominator, denominator, CochainComplex.πTruncGE_naturality]
  rw [e, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem first_natural (x : (normalized b T B).homology 1) :
    firstDerived a T ε hε hT ((homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1).hom x) =
      Q.map (CochainComplex.truncGEMap r 1) ≫ firstDerived b T ε hε hT x := by
  change shiftHom a T hT (firstSlots a T ε hε _) = _ ≫ shiftHom b T hT (firstSlots b T ε hε x)
  rw [shiftHom_apply, shiftHom_apply, lift_natural r T ε hε hT, Q.map_comp, Category.assoc,
    ← Category.assoc (Q.map (CochainComplex.truncGEMap r 1)), denominator_square, Category.assoc]

theorem pi_natural (p : piOne (simplicialWord b T B)) :
    (piDerived a T ε hε hT (piMap (pre r T B) p)).toAdd =
      Q.map (CochainComplex.truncGEMap r 1) ≫ (piDerived b T ε hε hT p).toAdd := by
  change firstDerived a T ε hε hT (piHomology _ (piMap (pre r T B) p)).toAdd =
    _ ≫ firstDerived b T ε hε hT (piHomology _ p).toAdd
  rw [naturality, first_natural]

include hε hT in
theorem bijective [QuasiIso r] :
    Function.Bijective (piMap (pre r T B)) := by
  haveI : IsIso (Q.map (CochainComplex.truncGEMap r 1)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr ((CochainComplex.quasiIso_truncGEMap_iff r 1).mpr
      (fun i _ => inferInstance))
  constructor
  · intro p q h
    apply (piDerived b T ε hε hT).injective
    apply Multiplicative.toAdd.injective
    rw [← cancel_epi (Q.map (CochainComplex.truncGEMap r 1)), ← pi_natural, ← pi_natural, h]
  · intro p
    let u := Q.map (CochainComplex.truncGEMap r 1)
    let y := Multiplicative.ofAdd (inv u ≫ (piDerived a T ε hε hT p).toAdd)
    refine ⟨(piDerived b T ε hε hT).symm y, ?_⟩
    apply (piDerived a T ε hε hT).injective
    apply Multiplicative.toAdd.injective
    rw [pi_natural, MulEquiv.apply_symm_apply]
    exact IsIso.hom_inv_id_assoc u _

include hε hT in
theorem map_eq (s : P a ⟶ P b) (e : Q.map r = Q.map s) :
    piMap (pre r T B) = piMap (pre s T B) := by
  have he : Q.map (CochainComplex.truncGEMap r 1) = Q.map (CochainComplex.truncGEMap s 1) := by
    rw [← cancel_mono (denominatorIso b).inv, denominator_square, denominator_square, e]
  apply MonoidHom.ext
  intro p
  apply (piDerived a T ε hε hT).injective
  apply Multiplicative.toAdd.injective
  rw [pi_natural, pi_natural, he]

include hε hT in
theorem homotopic (s : P a ⟶ P b) (h : Homotopy r s) :
    piMap (pre r T B) = piMap (pre s T B) :=
  map_eq r T ε hε hT s (HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy h)

def piEquiv (ε : B →ₗ[A] A) (hε : ε 1 = 1) (hT : IsZero (T.X (-1))) [QuasiIso r] :
    piOne (simplicialWord b T B) ≃* piOne (simplicialWord a T B) :=
  MulEquiv.ofBijective (piMap (pre r T B)) (bijective r T ε hε hT)

end GLCAmitsurChange
