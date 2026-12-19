import GLCAffineCechSheaf
import GLCAmitsurRoundTrip

/-! Coaction-preserving maps commute with the two actual overlap pullbacks. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffinePullbackNatural
open GLCAffineOverlapScheme GLCAffineOverlapModule GLCAffineCechTransition
open GLCAmitsurCoaction GLCAmitsurRoundTrip

namespace GLCAffineCechSheaf
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 280000
set_option maxRecDepth 650
set_option quotPrecheck false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {P Q : ModuleCat.{u} B} [Module A P] [IsScalarTower A B P]
  [Module A Q] [IsScalarTower A B Q] {D : Datum A B P} {D' : Datum A B Q}
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B

private theorem right_natural (f : P ⟶ Q) (x : B ⊗[A] P) :
    AlgebraTensorModule.lTensor RR RR f.hom ((rightEquiv A B P).symm x) =
      (rightEquiv A B Q).symm (AlgebraTensorModule.lTensor B B (f.hom.restrictScalars A) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b p =>
    rw [rightEquiv_symm_tmul, AlgebraTensorModule.lTensor_tmul,
      AlgebraTensorModule.lTensor_tmul, rightEquiv_symm_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem unit_image (p : P) :
    cechTransition A B P D (leftTmul A B P 1 p) = (rightEquiv A B P).symm (D.rho p) := by
  apply (rightEquiv A B P).injective
  rw [cechTransition_unit, LinearEquiv.apply_symm_apply]

private theorem unit_natural (f : P ⟶ Q) (hf : Preserves A B D D' f.hom) (p : P) :
    cechTransition A B Q D' (leftTmul A B Q 1 (f.hom p)) =
      AlgebraTensorModule.lTensor RR RR f.hom
        (cechTransition A B P D (leftTmul A B P 1 p)) := by
  rw [unit_image, unit_image, right_natural, hf]

private theorem tmul_natural (f : P ⟶ Q) (hf : Preserves A B D D' f.hom) (b : CC) (p : P) :
    cechTransition A B Q D' (leftTmul A B Q b (f.hom p)) =
      AlgebraTensorModule.lTensor RR RR f.hom
        (cechTransition A B P D (leftTmul A B P b p)) := by
  have smul (M : ModuleCat.{u} B) (m : M) :
      (show RR from b) • leftTmul A B M 1 m = leftTmul A B M b m := by
    change b • ((1 : CC) ⊗ₜ[B] m) = b ⊗ₜ[B] m
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← smul, ← smul P p, map_smul, map_smul, map_smul, unit_natural A B f hf]

private def leftMap (f : P ⟶ Q) :
    ModuleCat.of RR (LeftExtension A B P) ⟶ ModuleCat.of RR (LeftExtension A B Q) :=
  (tensorFunctor B CC).map f

private theorem module_square (f : P ⟶ Q) (hf : Preserves A B D D' f.hom) :
    leftMap A B f ≫ (cechTransition A B Q D').toModuleIso.hom =
      (cechTransition A B P D).toModuleIso.hom ≫ (tensorFunctor B RR).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change CC ⊗[B] P at x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b p =>
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have he : (leftMap A B f).hom (leftTmul A B P b p) = leftTmul A B Q b (f.hom p) :=
      tensorFunctor_tmul (S := CC) f b p
    exact (congrArg (cechTransition A B Q D') he).trans (tmul_natural A B f hf b p)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem change_projection {X Y : Scheme.{u}} {g g' : X ⟶ Y} (e : g = g')
    {C : Type v} [Category.{w} C] (T : C ⥤ X.Modules)
    {L M : Y.Modules} {U V U' V' : C} (a : L ⟶ M) (b : U ⟶ V) (b' : U' ⟶ V')
    (u : U = U') (v : V = V') (hb : b ≫ eqToHom v = eqToHom u ≫ b')
    (i : (pull g').obj L ≅ T.obj U) (j : (pull g').obj M ≅ T.obj V)
    (h : (pull g').map a ≫ j.hom = i.hom ≫ T.map b) :
    (pull g).map a ≫ (eqToIso (congrArg (fun t => (pull t).obj M) e) ≪≫
      j ≪≫ eqToIso (congrArg T.obj v)).hom =
    (eqToIso (congrArg (fun t => (pull t).obj L) e) ≪≫ i ≪≫
      eqToIso (congrArg T.obj u)).hom ≫ T.map b' := by
  subst g' U' V'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hb
  subst b'
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id, Category.id_comp, h]

-- Keep the equality of the two module presentations explicit until after
-- applying pullback naturality, as in the definition of firstPullIso.
private theorem tensor_projection {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {M N : ModuleCat.{u} R} (f : M ⟶ N)
    {g : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)}
    (e : g = Spec.map (CommRingCat.ofHom (algebraMap R S)))
    {U V : ModuleCat.{u} S} (a : U ⟶ V)
    (eu : GLCAffineLocalizedBaseChange.Over (S := S) M = U)
    (ev : GLCAffineLocalizedBaseChange.Over (S := S) N = V)
    (ha : (tensorFunctor R S).map f ≫ eqToHom ev = eqToHom eu ≫ a)
    (i : (pull g).obj (tilde M) ≅ tilde U) (j : (pull g).obj (tilde N) ≅ tilde V)
    (hi : i = eqToIso (congrArg (fun t => (pull t).obj (tilde M)) e) ≪≫
        (pullToTensorNatIso (R := R) (S := S)).app M ≪≫
        eqToIso (congrArg (fun W : ModuleCat S => tilde W) eu))
    (hj : j = eqToIso (congrArg (fun t => (pull t).obj (tilde N)) e) ≪≫
        (pullToTensorNatIso (R := R) (S := S)).app N ≪≫
        eqToIso (congrArg (fun W : ModuleCat S => tilde W) ev)) :
    (pull g).map ((tildeFunctor R).map f) ≫ j.hom = i.hom ≫ (tildeFunctor S).map a := by
  subst i j
  exact change_projection e (tildeFunctor S) ((tildeFunctor R).map f)
    ((tensorFunctor R S).map f) a eu ev ha
    ((pullToTensorNatIso (R := R) (S := S)).app M)
    ((pullToTensorNatIso (R := R) (S := S)).app N)
    (pullToTensor_natural (S := S) f)

omit [Module A P] [IsScalarTower A B P] [Module A Q] [IsScalarTower A B Q] in
private theorem first_natural (f : P ⟶ Q) :
    (pull (first A B)).map ((tildeFunctor B).map f) ≫ (firstPullIso A B Q).hom =
      (firstPullIso A B P).hom ≫ (tildeFunctor RR).map (leftMap A B f) := by
  have e : first A B = Spec.map (CommRingCat.ofHom (algebraMap B CC)) := by
    unfold first
    congr 1
  have h := tensor_projection (R := B) (S := CC) f e (leftMap A B f) rfl rfl
    (by rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
    (firstPullIso A B P) (firstPullIso A B Q) rfl rfl
  exact h

omit [Module A P] [IsScalarTower A B P] [Module A Q] [IsScalarTower A B Q] in
private theorem second_natural (f : P ⟶ Q) :
    (pull (second A B)).map ((tildeFunctor B).map f) ≫ (secondPullIso A B Q).hom =
      (secondPullIso A B P).hom ≫ (tildeFunctor RR).map ((tensorFunctor B RR).map f) :=
  (pullToTensorNatIso (R := B) (S := RR)).hom.naturality f

private theorem transport_square {C : Type u} {H : Type v} [Category C] [Category H]
    (T : C ⥤ H) {L L' R R' : C} {X X' Y Y' : H}
    (i : L ≅ R) (j : L' ≅ R') (a : L ⟶ L') (b : R ⟶ R')
    (l : X ≅ T.obj L) (l' : X' ≅ T.obj L') (r : Y ≅ T.obj R) (r' : Y' ≅ T.obj R')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : a ≫ j.hom = i.hom ≫ b)
    (hl : f ≫ l'.hom = l.hom ≫ T.map a) (hr : g ≫ r'.hom = r.hom ≫ T.map b) :
    f ≫ (l' ≪≫ T.mapIso j ≪≫ r'.symm).hom =
      (l ≪≫ T.mapIso i ≪≫ r.symm).hom ≫ g := by
  apply (cancel_mono r'.hom).mp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, hr, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hl, Category.assoc, ← T.map_comp, h, T.map_comp]

/-- A coaction-preserving map intertwines the actual pullbacks on the double overlap. -/
theorem cechSheafIso_natural (f : P ⟶ Q) (hf : Preserves A B D D' f.hom) :
    (pull (first A B)).map ((tildeFunctor B).map f) ≫ (cechSheafIso A B Q D').hom =
      (cechSheafIso A B P D).hom ≫ (pull (second A B)).map ((tildeFunctor B).map f) := by
  have h := transport_square (tildeFunctor RR)
    (X := (pull (first A B)).obj (tilde P)) (X' := (pull (first A B)).obj (tilde Q))
    (Y := (pull (second A B)).obj (tilde P)) (Y' := (pull (second A B)).obj (tilde Q))
    (L := ModuleCat.of RR (LeftExtension A B P)) (L' := ModuleCat.of RR (LeftExtension A B Q))
    (R := ModuleCat.of RR (RR ⊗[B] P)) (R' := ModuleCat.of RR (RR ⊗[B] Q))
    (cechTransition A B P D).toModuleIso (cechTransition A B Q D').toModuleIso
    (leftMap A B f) ((tensorFunctor B RR).map f)
    (firstPullIso A B P) (firstPullIso A B Q) (secondPullIso A B P) (secondPullIso A B Q)
    ((pull (first A B)).map ((tildeFunctor B).map f))
    ((pull (second A B)).map ((tildeFunctor B).map f))
    (module_square A B f hf) (first_natural A B f) (second_natural A B f)
  exact h


private theorem reflect_square {C : Type u} {H : Type v} [Category C] [Category H]
    (T : C ⥤ H) [T.Faithful] {L L' R R' : C} {X X' Y Y' : H}
    (i : L ≅ R) (j : L' ≅ R') (a : L ⟶ L') (b : R ⟶ R')
    (l : X ≅ T.obj L) (l' : X' ≅ T.obj L') (r : Y ≅ T.obj R) (r' : Y' ≅ T.obj R')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (hl : f ≫ l'.hom = l.hom ≫ T.map a) (hr : g ≫ r'.hom = r.hom ≫ T.map b)
    (h : f ≫ (l' ≪≫ T.mapIso j ≪≫ r'.symm).hom =
      (l ≪≫ T.mapIso i ≪≫ r.symm).hom ≫ g) :
    a ≫ j.hom = i.hom ≫ b := by
  apply T.map_injective
  apply (cancel_epi l.hom).mp
  have e := congrArg (fun z => z ≫ r'.hom) h
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, hr, Iso.inv_hom_id_assoc] at e
  rw [← Category.assoc, hl, Category.assoc] at e
  rw [T.map_comp, T.map_comp]
  exact e

/-- Reflect the geometric square using faithfulness on the overlap.
Testing the linear square at 1 ⊗ p recovers equivariance of the coactions. -/
theorem preserves_of_cechSheafIso [Functor.Faithful (tildeFunctor (RightRing A B))]
    (f : P ⟶ Q)
    (h : (pull (first A B)).map ((tildeFunctor B).map f) ≫ (cechSheafIso A B Q D').hom =
      (cechSheafIso A B P D).hom ≫ (pull (second A B)).map ((tildeFunctor B).map f)) :
    Preserves A B D D' f.hom := by
  have e := reflect_square (tildeFunctor RR)
    (X := (pull (first A B)).obj (tilde P)) (X' := (pull (first A B)).obj (tilde Q))
    (Y := (pull (second A B)).obj (tilde P)) (Y' := (pull (second A B)).obj (tilde Q))
    (L := ModuleCat.of RR (LeftExtension A B P)) (L' := ModuleCat.of RR (LeftExtension A B Q))
    (R := ModuleCat.of RR (RR ⊗[B] P)) (R' := ModuleCat.of RR (RR ⊗[B] Q))
    (cechTransition A B P D).toModuleIso (cechTransition A B Q D').toModuleIso
    (leftMap A B f) ((tensorFunctor B RR).map f)
    (firstPullIso A B P) (firstPullIso A B Q) (secondPullIso A B P) (secondPullIso A B Q)
    ((pull (first A B)).map ((tildeFunctor B).map f))
    ((pull (second A B)).map ((tildeFunctor B).map f))
    (first_natural A B f) (second_natural A B f) h
  intro p
  have k := congrArg (fun a : ModuleCat.of RR (LeftExtension A B P) ⟶
    ModuleCat.of RR (RR ⊗[B] Q) => a.hom (leftTmul A B P 1 p)) e
  change cechTransition A B Q D' (leftTmul A B Q 1 (f.hom p)) =
    AlgebraTensorModule.lTensor RR RR f.hom
      (cechTransition A B P D (leftTmul A B P 1 p)) at k
  rw [unit_image, unit_image, right_natural] at k
  exact (rightEquiv A B Q).symm.injective k

end
end GLCAffineCechSheaf
