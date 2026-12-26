import GLCJetSkyLocal

namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring

open Spec (structureSheaf)

def readLocal : ((structureSheaf Q).presheaf.stalk (mark k)) →+* D := IsLocalization.lift (M := (mark k).asIdeal.primeCompl)
    (g := atZero k) (fun a => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      (isUnit_iff_ne_zero.mpr a.property))

theorem readLocal_on (a : Q) : readLocal k (algebraMap Q ((structureSheaf Q).presheaf.stalk (mark k)) a) = atZero k a :=
  IsLocalization.lift_eq _ _

variable [CharZero k]
local notation "F" => pullback (moment k) (Infiber.upperMap k)

def vertex : (F : Scheme.{u}) := (nx k).base (mark k)

def probe : (F : Scheme.{u}).presheaf.stalk (vertex k) →+* D :=
  (readLocal k).comp ((nx k).stalkMap (mark k)).hom

theorem probe_detect (s : (F : Scheme.{u}).presheaf.stalk (vertex k)) (hs : IsNilpotent s)
    (h : probe k s = 0) : s = 0 := by
  haveI : IsOpenImmersion (nx k) := (open_base (nx_open k)).1
  apply (asIso ((nx k).stalkMap (mark k))).commRingCatIsoToRingEquiv.injective
  change (nx k).stalkMap _ s = (nx k).stalkMap _ 0
  rw [map_zero]
  exact at_mark k (S := ((structureSheaf Q).presheaf.stalk (mark k))) (readLocal k) (readLocal_on k) _ (hs.map _) h

theorem away (z : (F : Scheme.{u})) (hz : z ≠ vertex k)
    (s : (F : Scheme.{u}).presheaf.stalk z) (hs : IsNilpotent s) : s = 0 := by
  obtain ⟨b,hb⟩ := covers k ((pullback.fst (moment k) (Infiber.upperMap k)).base z)
  cases b
  · obtain ⟨w,rfl⟩ := ((open_base (nx_open k)).2 z).mpr hb
    haveI : IsOpenImmersion (nx k) := (open_base (nx_open k)).1
    apply (asIso ((nx k).stalkMap w)).commRingCatIsoToRingEquiv.injective
    change (nx k).stalkMap _ s = (nx k).stalkMap _ 0
    rw [map_zero]
    exact off k (S := (structureSheaf Q).presheaf.stalk w) w
      (fun e => hz (congrArg (nx k).base e)) _ (hs.map _)
  · obtain ⟨w,rfl⟩ := ((open_base (sy_open k)).2 z).mpr hb
    haveI : IsOpenImmersion (sy k) := (open_base (sy_open k)).1
    apply (asIso ((sy k).stalkMap w)).commRingCatIsoToRingEquiv.injective
    change (sy k).stalkMap _ s = (sy k).stalkMap _ 0
    rw [map_zero]
    obtain ⟨t,r,ht,hr,he⟩ := clear (R := P) (S := (structureSheaf P).presheaf.stalk w)
      (PrimeSpectrum.asIdeal w).primeCompl _ (hs.map ((sy k).stalkMap w).hom)
    apply ht.mul_left_cancel
    rw [he,hr.eq_zero,map_zero,mul_zero]

def baseScalars : D →+* Γ(F, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of D)).inv ≫
    (pullback.snd (moment k) (Infiber.upperMap k)).appTop).hom

theorem probe_base (a : D) :
    probe k ((F : Scheme.{u}).presheaf.germ ⊤ (vertex k) trivial (baseScalars k a)) = a := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of D)).inv ≫
      (pullback.snd (moment k) (Infiber.upperMap k)).appTop ≫ (nx k).appTop =
      CommRingCat.ofHom (coeff k) ≫ (Scheme.ΓSpecIso (CommRingCat.of Q)).inv := by
    rw [← Scheme.comp_appTop,nx,pullback.lift_snd,thickBase,
      Scheme.ΓSpecIso_inv_naturality]
  change readLocal k ((nx k).stalkMap _ ((F : Scheme.{u}).presheaf.germ ⊤ ((nx k).base (mark k)) trivial _)) = _
  rw [Scheme.stalkMap_germ_apply]
  have e : (nx k).appTop (baseScalars k a) =
      (Scheme.ΓSpecIso (CommRingCat.of Q)).inv (coeff k a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
  change readLocal k ((sp Q).presheaf.germ ⊤ _ trivial ((nx k).appTop _)) = _
  rw [e]
  exact (readLocal_on k (coeff k a)).trans (atZero_coeff k a)

end
end GLCJet.Sky
