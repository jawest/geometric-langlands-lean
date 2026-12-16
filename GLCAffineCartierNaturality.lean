import GLCAffineCartierExample

/-!
# Naturality of the two Cartier restrictions

A matching map gives a Laurent-linear map in the common frame. Both
restriction squares are squares of actual tilde sheaf morphisms, tested
on affine numerators and extended by uniqueness.
-/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeHomUnique
open GLCAffineTildeFunctor
namespace GLCAffineCartier.Descent
open TwoChart Punctured Geometry Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

variable {k : Type u} [Field k]
local notation "B" => AwayX k
local notation "Sₓ" => Submonoid.powers (X : k[X])

section
variable {C D : Chart (baseOpen k)} (f : C ⟶ D)

def laurentMap : laurentModule C ⟶ laurentModule D := by
  let a := ((downstairs k).ι.map f.overlap).hom
  refine ModuleCat.ofHom (X := laurentModule C) (Y := laurentModule D)
    { toFun := a, map_add' := a.map_add, map_smul' := ?_ }
  intro b x
  exact move_scalar C.overlap.property D.overlap.property (RingHom.id B)
    a.toAddMonoidHom (fun r y => (map_smul a r y).trans
      (act_polynomial D.overlap.property r (a y)).symm) b x

theorem chart_natural (x : C.affine) :
    ((downstairs k).ι.map f.overlap) (chartValue C x) = chartValue D (f.affine x) := by
  have he : C.frame.inv ≫ f.overlap = (baseOpen k).map f.affine ≫ D.frame.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← f.square, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let v := LocalizedModule.mkLinearMap Sₓ C.affine x
  have hv : (downstairs k).ι.map ((baseOpen k).map f.affine) v =
      LocalizedModule.mkLinearMap Sₓ D.affine (f.affine x) :=
    IsLocalizedModule.map_apply Sₓ (LocalizedModule.mkLinearMap Sₓ C.affine)
      (LocalizedModule.mkLinearMap Sₓ D.affine) f.affine.hom x
  exact (congrArg (fun m : (baseOpen k).obj C.affine ⟶ D.overlap => (downstairs k).ι.map m v) he).trans
    (congrArg ((downstairs k).ι.map D.frame.inv) hv)

end

variable {P Q : Modules k} (f : P ⟶ Q)

theorem reversed_natural (x : P.infinity.affine) :
    laurentMap f.zero (reverseChange P (chartValue P.infinity x)) =
      reverseChange Q (chartValue Q.infinity (f.infinity.affine x)) :=
  (backward_square f (chartValue P.infinity x)).trans
    (congrArg (reverseChange Q) (chart_natural f.infinity x))

abbrev chartSheaf (C : Chart (baseOpen k)) := tilde C.affine
abbrev common (P : Modules k) := tilde (laurentModule P.zero)

def chartArrow {C D : Chart (baseOpen k)} (a : C ⟶ D) :
    chartSheaf C ⟶ chartSheaf D := (tildeFunctor k[X]).map a.affine

def commonArrow : common P ⟶ common Q :=
  (tildeFunctor B).map (laurentMap f.zero)

abbrev zeroFrame (P : Modules k) := (zero_comparison P).choose
abbrev infinityFrame (P : Modules k) := (infinity_comparison P).choose

theorem tilde_numerator {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
    (a : M ⟶ N) (x : M) :
    ((tildeFunctor R).map a).val.app (op ⊤) (numerator M ⊤ x) = numerator N ⊤ (a x) :=
  GLCAffineTildeMap.onSections_const a.hom ⊤ x 1 (fun _ _ => Submonoid.one_mem _)

section
variable {R T : Type u} [CommRing R] [CommRing T]
  {M N : ModuleCat.{u} R} {U V : ModuleCat.{u} T}
  {g : Spec (.of T) ⟶ Spec (.of R)}

private theorem numerator_square (a : M ⟶ N) (b : U ⟶ V)
    (c : tilde M ⟶ (push g).obj (tilde U)) (d : tilde N ⟶ (push g).obj (tilde V))
    (u : M → U) (v : N → V)
    (hc : ∀ x, c.val.app (op ⊤) (numerator M ⊤ x) = numerator U ⊤ (u x))
    (hd : ∀ x, d.val.app (op ⊤) (numerator N ⊤ x) = numerator V ⊤ (v x))
    (h : ∀ x, b (u x) = v (a x)) :
    (tildeFunctor R).map a ≫ d = c ≫ (push g).map ((tildeFunctor T).map b) := by
  apply hom_ext_of_numerator
  intro x
  change d.val.app (op ⊤) (((tildeFunctor R).map a).val.app (op ⊤) (numerator M ⊤ x)) =
    ((tildeFunctor T).map b).val.app (op ⊤) (c.val.app (op ⊤) (numerator M ⊤ x))
  rw [tilde_numerator, hd, hc, tilde_numerator, h]

end

theorem zero_square :
    chartArrow f.zero ≫ (schemeAdj (zeroMap k)).homEquiv _ _ (zeroFrame Q).hom =
    (schemeAdj (zeroMap k)).homEquiv _ _ (zeroFrame P).hom ≫
      (push (zeroMap k)).map (commonArrow f) :=
  numerator_square f.zero.affine (laurentMap f.zero) _ _ (chartValue P.zero)
    (chartValue Q.zero) (zero_comparison P).choose_spec (zero_comparison Q).choose_spec
    (chart_natural f.zero)

theorem infinity_square :
    chartArrow f.infinity ≫ (schemeAdj (infinityMap k)).homEquiv _ _ (infinityFrame Q).hom =
    (schemeAdj (infinityMap k)).homEquiv _ _ (infinityFrame P).hom ≫
      (push (infinityMap k)).map (commonArrow f) :=
  numerator_square f.infinity.affine (laurentMap f.zero) _ _
    (fun x => reverseChange P (chartValue P.infinity x))
    (fun x => reverseChange Q (chartValue Q.infinity x))
    (infinity_comparison P).choose_spec (infinity_comparison Q).choose_spec
    (reversed_natural f)

end
end GLCAffineCartier.Descent
