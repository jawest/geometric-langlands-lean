import GLCAffineCechSheafLift13
import GLCAffineCechSheafLift23
import GLCAffineCechSheafCancellation
import GLCAffinePullbackTowerPaths

/-! Canonical pullback routes for the actual right Čech sheaf models. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffinePullbackTower GLCAffineCechFace12Model
open GLCAffineTildeFunctor GLCAffinePullbackNatural GLCAffinePullbackHom
open GLCAffineOverlapModule GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineCechSheafCancellation

namespace GLCAffineCechRightAlignment
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
set_option quotPrecheck false

section Face13
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
attribute [local instance] GLCAffineCechFace13Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace13Coordinates.faceTower
variable (P : ModuleCat.{u} B)
local notation "MC" => GLCAffineLocalizedBaseChange.Over (S := RR) P
local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap B RR))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap RR TR))
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap B TR))
local notation "a" => (pullToTensorNatIso (R := B) (S := RR)).app P
local notation "b" => (pullToTensorNatIso (R := RR) (S := TR)).app MC
local notation "c" => right13Cancel A B P
local notation "d" => (pullToTensorNatIso (R := B) (S := TR)).app P
local notation "e" => specTower (R := B) (S := RR) (T := TR)
local notation "l" => ((pullAlong (g := gMap) (f := fMap) (k := kMap) e).app (tilde P)).hom

/-- The comparison on the iterated route, before removing the pullback transport. -/
theorem right13_route :
    (pull gMap).map (Iso.hom a) ≫ (Iso.hom b) ≫ (Iso.hom c) = l ≫ (Iso.hom d) :=
  @GLCAffinePullbackTowerPaths.tower_path B RR TR _ _ _ _ _ _ _ P

end Face13

section Face23
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace23Coordinates.faceTower
variable (P : ModuleCat.{u} B)
local notation "MC" => GLCAffineLocalizedBaseChange.Over (S := RR) P
local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap B RR))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap RR TR))
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap B TR))
local notation "a" => (pullToTensorNatIso (R := B) (S := RR)).app P
local notation "b" => (pullToTensorNatIso (R := RR) (S := TR)).app MC
local notation "c" => right23Cancel A B P
local notation "d" => (pullToTensorNatIso (R := B) (S := TR)).app P
local notation "e" => specTower (R := B) (S := RR) (T := TR)
local notation "l" => ((pullAlong (g := gMap) (f := fMap) (k := kMap) e).app (tilde P)).hom

/-- The comparison on the iterated route, before removing the pullback transport. -/
theorem right23_route :
    (pull gMap).map (Iso.hom a) ≫ (Iso.hom b) ≫ (Iso.hom c) = l ≫ (Iso.hom d) :=
  @GLCAffinePullbackTowerPaths.tower_path B RR TR _ _ _ _ _ _ _ P

end Face23

private theorem cancel_route {C : Type w} [Category.{v} C] {W X Y Z T : C}
    (a : W ≅ X) (b : X ≅ Z) (c : Z ≅ T) (d : X ≅ T) (f : W ⟶ Y) (g : Y ⟶ Z)
    (r : a.hom ≫ b.hom = f ≫ g) (h : f ≫ g ≫ c.hom = a.hom ≫ d.hom) :
    b ≪≫ c = d := by
  apply Iso.ext
  apply (cancel_epi a.hom).mp
  rw [Iso.trans_hom, ← Category.assoc, r, Category.assoc, h]

-- Remove the comparison from the iterated pullback before specializing the sheaves.
private theorem normalize_right {X Y Z : Scheme.{u}} {q : X ⟶ Y} {f : Y ⟶ Z}
    {k l : X ⟶ Z} {C : Type w} [Category.{v} C]
    {F : C ⥤ Y.Modules} {G : C ⥤ X.Modules} {K : Z.Modules} {U : C} {V : X.Modules}
    (n : F ⋙ pull q ≅ G) (ef : q ≫ f = k) (d : k = l) (e : q ≫ f = l)
    (α : (pull f).obj K ≅ F.obj U) (β : G.obj U ≅ V) (γ : (pull l).obj K ≅ V)
    (h : (pull q).map α.hom ≫ (n.app U).hom ≫ β.hom =
      ((pullAlong e).app K).hom ≫ γ.hom) :
    iteratedEndpoint n ef α ≪≫ β =
      eqToIso (congrArg (fun i => (pull i).obj K) d) ≪≫ γ := by
  cases d
  have hb := cancel_route (C := X.Modules) (W := (pull q).obj ((pull f).obj K))
    (X := (pull k).obj K) (Y := (pull q).obj (F.obj U)) (Z := G.obj U) (T := V)
    ((pullAlong e).app K) (iteratedEndpoint n e α) β γ
    ((pull q).map α.hom) (n.app U).hom (iteratedEndpoint_route n e α) h
  exact hb.trans (Iso.refl_trans γ).symm

section Tower
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
variable (P : ModuleCat.{u} R)
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "M" => GLCAffineLocalizedBaseChange.Over (S := S) P
local notation "N" => pullToTensorNatIso (R := S) (S := T)
local notation "a" => (pullToTensorNatIso (R := R) (S := S)).app P
local notation "b" => (tildeFunctor T).mapIso (cancelTensor (S := S) (T := T) P).toModuleIso
local notation "c" => (pullToTensorNatIso (R := R) (S := T)).app P

private theorem direct_of_route {l : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)}
    (d : l = Spec.map (CommRingCat.ofHom (algebraMap R T))) (ef : gMap ≫ fMap = l)
    (h : (pull gMap).map (Iso.hom a) ≫ ((N).app M).hom ≫ (Iso.hom b) =
      ((pullAlong (specTower (R := R) (S := S) (T := T))).app (tilde P)).hom ≫ (Iso.hom c)) :
    iteratedEndpoint (K := tilde P) (U := M) N ef a ≪≫ b =
      eqToIso (congrArg (fun i => (pull i).obj (tilde P)) d) ≪≫ c :=
  normalize_right (K := tilde P) (U := M) (q := gMap) (f := fMap) (k := l)
    (F := tildeFunctor S) (G := tensorFunctor S T ⋙ tildeFunctor T)
    (V := tilde (GLCAffineLocalizedBaseChange.Over (S := T) P))
    N ef d (specTower (R := R) (S := S) (T := T)) a b c h

end Tower

section Third
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B)
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
local notation "FT" => tildeFunctor ((B ⊗[A] B) ⊗[A] B)

/-- The normalized right endpoint on face 13 is direct extension in slot three. -/
theorem right13_direct :
    GLCAffineCechFace13Model.rightModel A B P ≪≫
      (FT).mapIso (GLCAffineCechSheafLift13.rightCancel A B P) =
        endpointIso A B P .third := by
  have h := @direct_of_route B RR TR _ _ _ _ (GLCAffineCechFace13Coordinates.faceAlgebra A B)
    _ (GLCAffineCechFace13Coordinates.faceTower A B) P (endpoint A B .third)
    (endpoint_eq_spec A B .third) (pair₁₃_second A B) (right13_route A B P)
  exact h

/-- The normalized right endpoint on face 23 is direct extension in slot three. -/
theorem right23_direct :
    GLCAffineCechFace23Model.rightModel A B P ≪≫
      (FT).mapIso (GLCAffineCechSheafLift23.rightCancel A B P) =
        endpointIso A B P .third := by
  have h := @direct_of_route B RR TR _ _ _ _ (GLCAffineCechFace23Coordinates.faceAlgebra A B)
    _ (GLCAffineCechFace23Coordinates.faceTower A B) P (endpoint A B .third)
    (endpoint_eq_spec A B .third) (pair₂₃_second A B) (right23_route A B P)
  exact h

/-- The right coordinates used in the normalized transitions agree as isomorphisms. -/
theorem shared_third :
    GLCAffineCechFace13Model.rightModel A B P ≪≫
      (FT).mapIso (GLCAffineCechSheafLift13.rightCancel A B P) =
    GLCAffineCechFace23Model.rightModel A B P ≪≫
      (FT).mapIso (GLCAffineCechSheafLift23.rightCancel A B P) :=
  (right13_direct A B P).trans (right23_direct A B P).symm

end Third

end
end GLCAffineCechRightAlignment
