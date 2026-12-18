import GLCProjectiveInferRealize

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.RigidLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! Automorphisms of the actual structure module and pullback of frames. -/
variable {Y Z : Scheme.{u}} {S : Z.Modules}

def coordEnd (Z : Scheme.{u}) : (𝒪 Z ⟶ 𝒪 Z) ≃ Γ(Z,⊤) :=
  (SheafOfModules.unitHomEquiv (𝒪 Z)).trans (sectionsTop (𝒪 Z))

theorem coord_comp (a b : 𝒪 Z ⟶ 𝒪 Z) :
    coordEnd Z (a ≫ b) = coordEnd Z a * coordEnd Z b := by
  let r := coordEnd Z a
  change b.val.app (op ⊤) r = r * coordEnd Z b
  have h := (b.val.app (op ⊤)).hom.map_smul r (1 : Γ(Z,⊤))
  change b.val.app (op ⊤) (show Γ(Z,⊤) from r * 1) = _ at h
  rw [mul_one] at h
  exact h

def unitValue (a : 𝒪 Z ≅ 𝒪 Z) : Γ(Z,⊤)ˣ where
  val := coordEnd Z a.hom
  inv := coordEnd Z a.inv
  val_inv := by rw [← coord_comp, a.hom_inv_id]; rfl
  inv_val := by rw [← coord_comp, a.inv_hom_id]; rfl

theorem read_inj : Function.Injective (unitValue (Z := Z)) :=
  fun _ _ h => Iso.ext ((coordEnd Z).injective (congrArg Units.val h))

def scalar (r : Γ(Z,⊤)ˣ) : 𝒪 Z ≅ 𝒪 Z where
  hom := (coordEnd Z).symm r.val
  inv := (coordEnd Z).symm r.inv
  hom_inv_id := by
    apply (coordEnd Z).injective
    rw [coord_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, r.val_inv]
    rfl
  inv_hom_id := by
    apply (coordEnd Z).injective
    rw [coord_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, r.inv_val]
    rfl

theorem read_scalar (r : Γ(Z,⊤)ˣ) : unitValue (scalar r) = r :=
  Units.ext ((coordEnd Z).apply_symm_apply r.val)

def restrict (p : Y ⟶ Z) (e : S ≅ 𝒪 Z) : (pull p).obj S ≅ 𝒪 Y :=
  (pull p).mapIso e ≪≫ pullUnitIso p

def ratioOf (e f : S ≅ 𝒪 Z) := unitValue (e.symm ≪≫ f)

theorem ratio_eq (e f : S ≅ 𝒪 Z) : ratioOf e f = 1 ↔ e = f := by
  constructor
  · intro h
    have H : e.symm ≪≫ f = Iso.refl _ := read_inj (h.trans (Units.ext (by rfl)))
    apply Iso.ext
    have t := congrArg Iso.hom H
    change e.inv ≫ f.hom = 𝟙 _ at t
    rw [← e.hom_inv_id_assoc f.hom, t, Category.comp_id]
  · rintro rfl
    apply Units.ext
    change coordEnd Z (e.inv ≫ e.hom) = 1
    rw [e.inv_hom_id]
    rfl

theorem ratio_post (e : S ≅ 𝒪 Z) (r : Γ(Z,⊤)ˣ) : ratioOf e (e ≪≫ scalar r) = r := by
  unfold ratioOf
  rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans, read_scalar]

theorem ratio_inj (e : S ≅ 𝒪 Z) : Function.Injective (ratioOf e) := by
  intro a b h
  have g : e.symm ≪≫ a = e.symm ≪≫ b := read_inj h
  exact Iso.ext ((cancel_epi e.inv).mp (congrArg Iso.hom g))

theorem ratio_restrict (p : Y ⟶ Z) (e f : S ≅ 𝒪 Z) :
    (ratioOf (restrict p e) (restrict p f)).val = p.appTop (ratioOf e f).val := by
  let a := ((restrict p e).symm ≪≫ restrict p f).hom
  have h : (pullUnitIso p).hom ≫ a = (pull p).map (e.inv ≫ f.hom) ≫ (pullUnitIso p).hom := by
    simp only [a, restrict, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  have g := congrArg ((schemeAdj p).homEquiv _ _) h
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    pullUnitIso_transpose] at g
  have H := congrArg (fun u : 𝒪 Z ⟶ (push p).obj (𝒪 Y) =>
    u.val.app (op ⊤) (1 : Γ(Z,⊤))) g
  change a.val.app (op ⊤) ((toPushUnit p).val.app (op ⊤) (1 : Γ(Z,⊤))) =
    (toPushUnit p).val.app (op ⊤) (ratioOf e f).val at H
  rw [toPushUnit_app, toPushUnit_app, map_one] at H
  exact H

end
end GLC1.ProjectiveLine.RigidLine
