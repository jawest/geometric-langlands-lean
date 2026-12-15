import GLCAffineCechSheafLift12
import GLCAffineCechSheafLift13
import GLCAffinePullbackTowerPaths

/-! The normalized sheaf endpoints on faces 12 and 13 both use the first insertion. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffinePullbackTower GLCAffinePullbackNatural
open GLCAffineTildeFunctor GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineOverlapScheme
open GLCAffineCechFace12Model (iteratedEndpoint iteratedEndpoint_route)

namespace GLCAffineCechFirstEndpoint
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000
set_option maxRecDepth 220
set_option quotPrecheck false

private theorem cancel_route {C : Type w} [Category.{v} C] {W X Y Z T : C}
    (a : W ≅ X) (b : X ≅ Z) (c : Z ≅ T) (d : X ≅ T) (f : W ⟶ Y) (g : Y ⟶ Z)
    (r : a.hom ≫ b.hom = f ≫ g) (h : f ≫ g ≫ c.hom = a.hom ≫ d.hom) :
    b ≪≫ c = d := by
  apply Iso.ext
  apply (cancel_epi a.hom).mp
  rw [Iso.trans_hom, ← Category.assoc, r, Category.assoc, h]

-- Remove the two changes of scheme map before cancelling the pullback comparison.
private theorem normalize {X Y Z : Scheme.{u}} {q : X ⟶ Y} {f f₀ : Y ⟶ Z} {l l₀ : X ⟶ Z}
    {C : Type w} [Category.{v} C] {F : C ⥤ Y.Modules} {G : C ⥤ X.Modules}
    {K : Z.Modules} {U : C} {V : X.Modules}
    (n : F ⋙ pull q ≅ G) (ef : q ≫ f = l)
    (e : f = f₀) (d : l = l₀) (h₀ : q ≫ f₀ = l₀)
    (α : (pull f₀).obj K ≅ F.obj U) (β : G.obj U ≅ V) (γ : (pull l₀).obj K ≅ V)
    (h : (pull q).map α.hom ≫ (n.app U).hom ≫ β.hom =
      ((pullAlong h₀).app K).hom ≫ γ.hom) :
    iteratedEndpoint n ef (eqToIso (congrArg (fun i => (pull i).obj K) e) ≪≫
      α ≪≫ Iso.refl _) ≪≫ β = eqToIso (congrArg (fun i => (pull i).obj K) d) ≪≫ γ := by
  cases e
  cases d
  have ha : Iso.refl _ ≪≫ α ≪≫ Iso.refl _ = α :=
    (Iso.refl_trans _).trans (Iso.trans_refl α)
  have hb := cancel_route (C := X.Modules) (W := (pull q).obj ((pull f).obj K))
    (X := (pull l).obj K) (Y := (pull q).obj (F.obj U)) (Z := G.obj U) (T := V)
    ((pullAlong h₀).app K) (iteratedEndpoint n h₀ α) β γ
    ((pull q).map α.hom) (n.app U).hom (iteratedEndpoint_route n h₀ α) h
  exact (congrArg (fun a => iteratedEndpoint (U := U) (K := K) n h₀ a ≪≫ β) ha).trans
    (hb.trans (Iso.refl_trans γ).symm)

section Tower
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap S T))
variable (P : ModuleCat.{u} R)
local notation "M" => GLCAffineLocalizedBaseChange.Over (S := S) P

/-- Compare an iterated endpoint with direct scalar extension. Retaining the
module identification in `firstPullIso` lets us check the cancellation in
`ModuleCat` before passing to the associated sheaves. -/
theorem first_route
    {f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)}
    {l : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)}
    (e : f = Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (d : l = Spec.map (CommRingCat.ofHom (algebraMap R T))) (ef : g ≫ f = l)
    (U : ModuleCat.{u} S) (eU : M = U)
    (b : (tensorFunctor S T).obj U ≅ GLCAffineLocalizedBaseChange.Over (S := T) P)
    (eb : (tensorFunctor S T).mapIso (eqToIso eU) ≪≫ b =
      (cancelTensor (S := S) (T := T) P).toModuleIso) :
    iteratedEndpoint (K := tilde P) (U := U) (q := g) (f := f)
      (f' := l) (F := tildeFunctor S) (G := tensorFunctor S T ⋙ tildeFunctor T)
      (pullToTensorNatIso (R := S) (S := T)) ef
      (eqToIso (congrArg (fun i => (pull i).obj (tilde P)) e) ≪≫
        (pullToTensorNatIso (R := R) (S := S)).app P ≪≫
        eqToIso (congrArg (fun N : ModuleCat S => tilde N) eU)) ≪≫
      (tildeFunctor T).mapIso b =
        eqToIso (congrArg (fun i => (pull i).obj (tilde P)) d) ≪≫
          (pullToTensorNatIso (R := R) (S := T)).app P := by
  subst U
  have be : b = (cancelTensor (S := S) (T := T) P).toModuleIso := by
    simpa only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans] using eb
  subst b
  exact normalize (K := tilde P) (U := M) (q := g) (f := f)
    (l := l) (F := tildeFunctor S) (G := tensorFunctor S T ⋙ tildeFunctor T)
    (V := tilde (GLCAffineLocalizedBaseChange.Over (S := T) P))
    (pullToTensorNatIso (R := S) (S := T)) ef e d
    (specTower (R := R) (S := S) (T := T))
    ((pullToTensorNatIso (R := R) (S := S)).app P)
    ((tildeFunctor T).mapIso (cancelTensor (S := S) (T := T) P).toModuleIso)
    ((pullToTensorNatIso (R := R) (S := T)).app P)
    (@GLCAffinePullbackTowerPaths.tower_path R S T _ _ _ _ _ _ _ P)

end Tower

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "CC" => (B ⊗[A] B)
local notation "TL" => SlotRing A B Slot.first
local notation "TT" => (CC ⊗[A] B)
variable (P : ModuleCat.{u} B)

/-- The first projection uses the ordinary left algebra on the overlap. -/
theorem first_map : first A B = Spec.map (CommRingCat.ofHom (algebraMap B CC)) := by
  unfold first
  congr 1

local notation "F" => tildeFunctor TT
local notation "LM" => ModuleCat.of (GLCAffineOverlapModule.RightRing A B)
  (GLCAffineCechTransition.LeftExtension A B P)

/-- Normalizing along the actual face 12 gives the direct first-slot endpoint. -/
theorem left12_direct :
    GLCAffineCechFace12Model.leftModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift12.leftCancel A B P) =
        endpointIso A B P .first := by
  have h := @first_route B CC TL _ _ _ _ (GLCAffineCechSheafLift12.leftFaceAlgebra A B)
    _ (GLCAffineCechSheafLift12.leftTower A B) P (first A B) (endpoint A B .first)
    (first_map A B) (endpoint_eq_spec A B .first) rfl
    LM rfl (GLCAffineCechSheafLift12.leftCancel A B P) (by
      rw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
      rfl)
  exact h

/-- Normalizing along face 13 uses the equality of its first projection with that of 12. -/
theorem left13_direct :
    GLCAffineCechFace13Model.leftModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift13.leftCancel A B P) =
        endpointIso A B P .first := by
  have h := @first_route B CC TL _ _ _ _ (GLCAffineCechSheafLift13.leftFaceAlgebra A B)
    _ (GLCAffineCechSheafLift13.leftTower A B) P (first A B) (endpoint A B .first)
    (first_map A B) (endpoint_eq_spec A B .first) (pair₁₃_first A B)
    LM rfl (GLCAffineCechSheafLift13.leftCancel A B P) (by
      rw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
      rfl)
  exact h

/-- The left coordinates used in the two normalized transitions agree as isomorphisms. -/
theorem shared_first :
    GLCAffineCechFace12Model.leftModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift12.leftCancel A B P) =
    GLCAffineCechFace13Model.leftModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift13.leftCancel A B P) :=
  (left12_direct A B P).trans (left13_direct A B P).symm

end
end GLCAffineCechFirstEndpoint
