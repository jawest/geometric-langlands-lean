import GLCAffineCechSheaf
import GLCAffinePullbackTowerPaths
import GLCAmitsurEffective

/-! The canonical affine coaction gives the geometric transition on a pullback. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineTildeBaseChangeMap
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffinePullbackNatural
open GLCAffinePullbackTower GLCAffineOverlapScheme GLCAffineOverlapModule
open GLCAffineCechTransition GLCAffineCechSheaf GLCAmitsurEffective

namespace GLCAffineCechGeometric
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 185000
set_option maxRecDepth 450
set_option quotPrecheck false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (M : ModuleCat.{u} A)
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B
local notation "P" => GLCAffineLocalizedBaseChange.Over (S := B) M
local notation "D" => canonical A B M
local notation "LM" => ModuleCat.of RR (LeftExtension A B P)
local notation "RM" => ModuleCat.of RR (RR ⊗[B] P)
local notation "DM" => GLCAffineLocalizedBaseChange.Over (S := RR) M
local notation "CT" => cechTransition A B P D

-- CC uses b ↦ b ⊗ 1 and RR uses b ↦ 1 ⊗ b. Their underlying A-algebras agree.
private def cancelLeft : LM ≅ DM := (cancelTensor (S := B) (T := CC) M).toModuleIso
private def cancelRight : RM ≅ DM := (cancelTensor (S := B) (T := RR) M).toModuleIso

private theorem unit_image (b : B) (m : M) :
    CT (leftTmul A B P 1 (b ⊗ₜ[A] m)) =
      (show RR from b ⊗ₜ[A] (1 : B)) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) := by
  apply (rightEquiv A B P).injective
  rw [cechTransition_unit, canonical_tmul, rightEquiv_tmul, one_smul]

/-- On pure tensors the cover coefficient moves into the first overlap slot. -/
theorem canonical_tmul (t : CC) (b : B) (m : M) :
    CT (leftTmul A B P t (b ⊗ₜ[A] m)) =
      (show RR from t * (b ⊗ₜ[A] (1 : B))) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) := by
  have e : (show RR from t) • leftTmul A B P 1 (b ⊗ₜ[A] m) =
      leftTmul A B P t (b ⊗ₜ[A] m) := by
    change t • ((1 : CC) ⊗ₜ[B] (b ⊗ₜ[A] m)) = t ⊗ₜ[B] (b ⊗ₜ[A] m)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← e, map_smul, unit_image, TensorProduct.smul_tmul', smul_eq_mul]

private theorem cancel_tmul (t : CC) (b : B) (m : M) :
    cancelTensor (S := B) (T := RR) M (CT (leftTmul A B P t (b ⊗ₜ[A] m))) =
      cancelTensor (S := B) (T := CC) M (t ⊗ₜ[B] (b ⊗ₜ[A] m)) := by
  rw [canonical_tmul, cancelTensor_tmul, one_smul, cancelTensor_tmul, Algebra.smul_def]
  exact congrArg (fun z : CC => z ⊗ₜ[A] m) (mul_comm t (b ⊗ₜ[A] (1 : B)))

private def transition : LM ≅ RM := (CT).toModuleIso

private theorem cancel_square :
    (transition A B M).hom ≫ (cancelRight A B M).hom = (cancelLeft A B M).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change CC ⊗[B] (B ⊗[A] M) at x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t p =>
    induction p using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b m => exact cancel_tmul A B M t b m

-- The first projection is presented by includeLeft, and the left extension
-- has a named carrier. Transport both identifications before using tower_path.
private theorem change_coordinates {C : Type*} {D₀ : Type*} [Category C] [Category D₀]
    (F : C ⥤ D₀) {U U' V : C} {X Y : D₀} (e : U = U')
    (a : X ⟶ Y) (i : Y ≅ F.obj U) (b : U ≅ V)
    (j : Y ≅ F.obj U') (b' : U' ≅ V)
    (hj : j = Iso.refl _ ≪≫ i ≪≫ eqToIso (congrArg F.obj e))
    (hb : eqToIso e ≪≫ b' = b)
    (p : X ⟶ F.obj V) (h : a ≫ i.hom ≫ (F.mapIso b).hom = p) :
    a ≫ j.hom ≫ (F.mapIso b').hom = p := by
  subst U'
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl] at hb hj
  subst j b'
  exact h

set_option maxRecDepth 185

-- Transport along the equality between a named projection and its scalar map.
-- The proof of the composite equality can change by proof irrelevance.
private theorem change_projection {C H I : Type*} [Category C] [Category H]
    {p : I → Prop} (F : I → C ⥤ H) {g g₀ : I}
    {N P₀ : C} {J V W : H}
    (u : ∀ x, p x → ((F x).obj N ≅ W))
    (eg : g = g₀) (eh : p g) (e₀ : p g₀)
    (a : N ≅ P₀) (i : (F g).obj P₀ ≅ J) (i₀ : (F g₀).obj P₀ ≅ J)
    (hi : i = eqToIso (congrArg (fun q => (F q).obj P₀) eg) ≪≫ i₀)
    (b : J ≅ V) (c : W ≅ V)
    (h : (F g₀).map a.hom ≫ i₀.hom ≫ b.hom = (u g₀ e₀).hom ≫ c.hom) :
    ((F g).mapIso a).hom ≫ i.hom ≫ b.hom = (u g eh).hom ≫ c.hom := by
  cases eg
  simp only [eqToIso_refl, Iso.refl_trans] at hi
  subst i
  exact h

section Tower
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
variable (N : ModuleCat.{u} R)
local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "MS" => GLCAffineLocalizedBaseChange.Over (S := S) N
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := T) N
local notation "outer" => (pullToTensorNatIso (R := S) (S := T)).app MS

-- Transfer tower_path to the named projection and named module.
private theorem route {g : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S)}
    (eg : g = gMap) (eh : g ≫ fMap = kMap) {U : ModuleCat.{u} T}
    (eu : GLCAffineLocalizedBaseChange.Over (S := T) MS = U)
    (b : U ≅ MT) (hb : eqToIso eu ≪≫ b = (cancelTensor (S := S) (T := T) N).toModuleIso)
    (i : (pull g).obj (tilde MS) ≅ tilde U)
    (hi : i = eqToIso (congrArg (fun q => (pull q).obj (tilde MS)) eg) ≪≫
      outer ≪≫ eqToIso (congrArg (fun V : ModuleCat T => tilde V) eu)) :
    ((pull g).mapIso ((pullToTensorNatIso (R := R) (S := S)).app N)).hom ≫ i.hom ≫
      ((tildeFunctor T).mapIso b).hom =
      ((pullAlong eh).app (tilde N)).hom ≫ ((pullToTensorNatIso (R := R) (S := T)).app N).hom := by
  let j := outer ≪≫ eqToIso (congrArg (fun V : ModuleCat T => tilde V) eu)
  have hh := change_coordinates (tildeFunctor T)
    (X := (pull gMap).obj ((pull fMap).obj (tilde N)))
    (Y := (pull gMap).obj (tilde MS)) (V := MT) eu
    ((pull gMap).map (pullToTensor (S := S) N)) outer (cancelTensor (S := S) (T := T) N).toModuleIso
    j b (Iso.refl_trans j).symm hb (((pullAlong (specTower (R := R) (S := S) (T := T))).app
      (tilde N)).hom ≫ pullToTensor (S := T) N)
    (@GLCAffinePullbackTowerPaths.tower_path R S T _ _ _ _ _ _ _ N)
  exact change_projection (p := fun q => q ≫ fMap = kMap) (fun q => pull q)
    (N := (pull fMap).obj (tilde N)) (P₀ := tilde MS) (J := tilde U) (V := tilde MT)
    (W := (pull kMap).obj (tilde N)) (fun _ h => (pullAlong h).app (tilde N))
    eg eh (specTower (R := R) (S := S) (T := T)) ((pullToTensorNatIso (R := R) (S := S)).app N)
    i j hi ((tildeFunctor T).mapIso b) ((pullToTensorNatIso (R := R) (S := T)).app N) hh

end Tower

set_option maxRecDepth 205
local notation "cov" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "baseMap" => Spec.map (CommRingCat.ofHom (algebraMap A RR))
local notation "baseIso" => (pullToTensorNatIso (R := A) (S := B)).app M
local notation "directIso" => (pullToTensorNatIso (R := A) (S := RR)).app M
local notation "FT" => tildeFunctor RR
local notation "L" => pull (first A B)
local notation "R₂" => pull (second A B)

private theorem second_base : second A B ≫ cov = baseMap :=
  specTower (R := A) (S := B) (T := RR)

private theorem first_base : first A B ≫ cov = baseMap :=
  (GLCAffineOverlapScheme.isPullback A B).w.trans (second_base A B)

-- Use the left B-action on the same underlying overlap ring as the right route.
private theorem first_route :
    ((L).mapIso baseIso).hom ≫ (firstPullIso A B P).hom ≫
      ((FT).mapIso (cancelLeft A B M)).hom =
      ((pullAlong (first_base A B)).app (tilde M)).hom ≫ (directIso).hom := by
  have h := @route A B RR _ _ _ _ (inferInstanceAs (Algebra B CC)) _
    (inferInstanceAs (IsScalarTower A B CC)) M (first A B) rfl (first_base A B)
    LM rfl (cancelLeft A B M) (by rw [eqToIso_refl, Iso.refl_trans]; rfl)
    (firstPullIso A B P) rfl
  exact h

private theorem second_route :
    ((R₂).mapIso baseIso).hom ≫ (secondPullIso A B P).hom ≫
      ((FT).mapIso (cancelRight A B M)).hom =
      ((pullAlong (second_base A B)).app (tilde M)).hom ≫ (directIso).hom :=
  @route A B RR _ _ _ _ _ _ _ M (second A B) rfl (second_base A B)
    RM rfl (cancelRight A B M) (by rw [eqToIso_refl, Iso.refl_trans]; rfl)
    (secondPullIso A B P) (by
      exact ((Iso.refl_trans _).trans (Iso.trans_refl (secondPullIso A B P))).symm)

private theorem map_square {C : Type*} {H : Type*} [Category C] [Category H]
    (F : C ⥤ H) {X Y Z : C} (a : X ≅ Y) (b : Y ≅ Z) (d : X ≅ Z)
    (h : a.hom ≫ b.hom = d.hom) :
    (F.mapIso a).hom ≫ (F.mapIso b).hom = (F.mapIso d).hom := by
  rw [Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← F.map_comp, h]

private theorem compare_routes {C : Type u} [Category.{v} C] {X Y U V J K W Z : C}
    (a : X ≅ U) (b : Y ≅ V) (l : U ≅ J) (r : V ≅ K) (t : J ≅ K)
    (s : J ≅ Z) (v : K ≅ Z) (p : X ≅ W) (q : Y ≅ W) (d : W ≅ Z)
    (hl : a.hom ≫ l.hom ≫ s.hom = p.hom ≫ d.hom)
    (hr : b.hom ≫ r.hom ≫ v.hom = q.hom ≫ d.hom)
    (ht : t.hom ≫ v.hom = s.hom) :
    a ≪≫ (l ≪≫ t ≪≫ r.symm) ≪≫ b.symm = p ≪≫ q.symm := by
  apply Iso.ext
  apply (cancel_mono (b.hom ≫ r.hom ≫ v.hom)).mp
  calc
    _ = a.hom ≫ l.hom ≫ s.hom := by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, ht]
    _ = p.hom ≫ d.hom := hl
    _ = _ := by rw [hr, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- The geometric comparison through the common composite to Spec A.
The equality of composites is the commutativity of the affine pullback square. -/
def geometric :
    (L).obj ((pull cov).obj (tilde M)) ≅ (R₂).obj ((pull cov).obj (tilde M)) :=
  (pullAlong (first_base A B)).app (tilde M) ≪≫
    ((pullAlong (second_base A B)).app (tilde M)).symm

/-- Transport the canonical scalar-extension coaction to the actual pullback. -/
def transported :
    (L).obj ((pull cov).obj (tilde M)) ≅ (R₂).obj ((pull cov).obj (tilde M)) :=
  (L).mapIso baseIso ≪≫ cechSheafIso A B P D ≪≫ ((R₂).mapIso baseIso).symm

/-- The canonical coaction on scalar extension gives exactly the geometric
descent isomorphism of the pulled-back associated sheaf. -/
theorem transported_eq_geometric : transported A B M = geometric A B M := by
  have ht := map_square FT (X := LM) (Y := RM) (Z := DM) (transition A B M)
    (cancelRight A B M) (cancelLeft A B M) (cancel_square A B M)
  have h := compare_routes
    (X := (L).obj ((pull cov).obj (tilde M)))
    (Y := (R₂).obj ((pull cov).obj (tilde M)))
    (U := (L).obj (tilde P)) (V := (R₂).obj (tilde P))
    (J := (FT).obj LM) (K := (FT).obj RM) (Z := (FT).obj DM) (W := (pull baseMap).obj (tilde M))
    ((L).mapIso baseIso) ((R₂).mapIso baseIso)
    (firstPullIso A B P) (secondPullIso A B P) ((FT).mapIso (transition A B M))
    ((FT).mapIso (cancelLeft A B M)) ((FT).mapIso (cancelRight A B M))
    ((pullAlong (first_base A B)).app (tilde M)) ((pullAlong (second_base A B)).app (tilde M))
    directIso (first_route A B M) (second_route A B M) ht
  exact h

end
end GLCAffineCechGeometric
