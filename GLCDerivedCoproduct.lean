import GLCExactColimitHomology
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Small coproducts in the ordinary derived category

The localization sends a chain coproduct to a derived coproduct
when coproducts of the given shape are exact. Representatives are
assembled using right fractions; uniqueness uses the left-fraction
description and glues componentwise null homotopies. This does not
assert a stable infinity-categorical coproduct.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true

namespace GLCFoundations

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

local notation "K" => CochainComplex C ℤ
local notation "Q" => DerivedCategory.Q (C := C)
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "Qh" => DerivedCategory.Qh (C := C)

private theorem derivedMap_eq_iff {X Y : K} (f g : X ⟶ Y) :
    (Q).map f = (Q).map g ↔ (Qh).map ((q).map f) = (Qh).map ((q).map g) := by
  let e := DerivedCategory.quotientCompQhIso C
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  change (Qh).map ((q).map f) ≫ e.hom.app Y = e.hom.app X ≫ (Q).map f at hf
  change (Qh).map ((q).map g) ≫ e.hom.app Y = e.hom.app X ≫ (Q).map g at hg
  constructor
  · intro h
    apply (cancel_mono (e.hom.app Y)).mp
    rw [hf, hg, h]
  · intro h
    apply (cancel_epi (e.hom.app X)).mp
    rw [← hf, ← hg, h]

private theorem derivedMap_eq_of_homotopy {X Y : K} {f g : X ⟶ Y} (h : Homotopy f g) :
    (Q).map f = (Q).map g :=
  (derivedMap_eq_iff f g).2 (congrArg (Qh).map (HomotopyCategory.eq_of_homotopy _ _ h))

/-- A chain map vanishing after localization becomes null homotopic
after precomposition by a quasi-isomorphism. -/
theorem derivedMap_eq_zero_lift {X Y : K} (f : X ⟶ Y) (hf : (Q).map f = 0) :
    ∃ (X' : K) (s : X' ⟶ X), QuasiIso s ∧ Nonempty (Homotopy (s ≫ f) 0) := by
  have h : (Qh).map ((q).map f) = (Qh).map ((q).map (0 : X ⟶ Y)) :=
    (derivedMap_eq_iff _ _).mp (by simpa using hf)
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  obtain ⟨X', s, hs, he⟩ := (W.map_eq_iff_precomp Qh _ _).mp h
  obtain ⟨X', rfl⟩ := HomotopyCategory.quotient_obj_surjective X'
  obtain ⟨s, rfl⟩ := (q).map_surjective s
  have hi : IsIso ((Q).map s) := ((NatIso.isIso_map_iff
    (DerivedCategory.quotientCompQhIso C) s).1
      (Localization.inverts Qh W ((q).map s) hs))
  refine ⟨X', s, (DerivedCategory.isIso_Q_map_iff_quasiIso C s).1 hi, ⟨?_⟩⟩
  apply HomotopyCategory.homotopyOfEq
  simpa [Functor.map_comp] using he

variable {I : Type*} [HasCoproductsOfShape I C]
  [HasExactColimitsOfShape (Discrete I) C]

private noncomputable def degreeCofan {G : I → K} (n : ℤ) :
    IsColimit ((HomologicalComplex.eval C (ComplexShape.up ℤ) n).mapCocone
      (Cofan.mk (∐ G) (Sigma.ι G))) :=
  isColimitOfPreserves _ (coproductIsCoproduct G)

private noncomputable def sumHomotopy {G : I → K} {Y : K} {f g : (∐ G) ⟶ Y}
    (h : ∀ j, Homotopy (Sigma.ι G j ≫ f) (Sigma.ι G j ≫ g)) : Homotopy f g where
  hom p r := (degreeCofan p).desc (⟨Y.X r, Discrete.natTrans (fun j => (h j.as).hom p r)⟩)
  zero p r hr := by
    apply (degreeCofan p).hom_ext
    rintro ⟨j⟩
    rw [(degreeCofan p).fac]
    simpa using (h j).zero p r hr
  comm p := by
    apply (degreeCofan p).hom_ext
    rintro ⟨j⟩
    have d (p r : ℤ) :
        (Sigma.ι G j).f p ≫ (∐ G).d p r = (G j).d p r ≫ (Sigma.ι G j).f r :=
      (Sigma.ι G j).comm p r
    change (Sigma.ι G j).f p ≫ f.f p =
      (Sigma.ι G j).f p ≫ (_ ≫ _ + _ ≫ _ + g.f p)
    simp only [Preadditive.comp_add, reassoc_of% (d _ _)]
    -- Each of the two degreewise descents restricts to the given homotopy.
    have fac (a b : ℤ) :
        (Sigma.ι G j).f a ≫ (degreeCofan a).desc
          (⟨Y.X b, Discrete.natTrans (fun l => (h l.as).hom a b)⟩) = (h j).hom a b :=
      (degreeCofan a).fac _ (Discrete.mk j)
    simp only [fac, reassoc_of% (fac _ _)]
    exact (h j).comm p

omit [HasDerivedCategory C] in
private theorem quasiIso_sigmaMap {F G : I → K} (s : ∀ j, F j ⟶ G j)
    (hs : ∀ j, QuasiIso (s j)) : QuasiIso (Limits.Sigma.map s) :=
  quasiIso_exactColimMap (Discrete.natTrans (F := Discrete.functor F)
    (G := Discrete.functor G) (fun j => s j.as)) (fun j => hs j.as)


omit [HasDerivedCategory C] [HasExactColimitsOfShape (Discrete I) C] in
@[reassoc]
private theorem sigmaMap_fac {F G : I → K} (s : ∀ j, F j ⟶ G j) (j : I) :
    Sigma.ι F j ≫ Limits.Sigma.map s = s j ≫ Sigma.ι G j :=
  ι_colimMap _ (Discrete.mk j)

private theorem sumMap_zero_of_each_zero {G : I → K} {Y : K} (g : (∐ G) ⟶ Y)
    (h : ∀ j, (Q).map (Sigma.ι G j ≫ g) = 0) : (Q).map g = 0 := by
  choose J s hs ho using fun j => derivedMap_eq_zero_lift (Sigma.ι G j ≫ g) (h j)
  let t := Limits.Sigma.map s
  letI : QuasiIso t := quasiIso_sigmaMap s hs
  have ht : Homotopy (t ≫ g) 0 := sumHomotopy (fun j => by
    have e : Sigma.ι J j ≫ (t ≫ g) = s j ≫ (Sigma.ι G j ≫ g) := by
      rw [← assoc, sigmaMap_fac, assoc]
    rw [e, comp_zero]
    exact (ho j).some)
  apply (cancel_epi ((Q).map t)).mp
  rw [← Functor.map_comp, comp_zero, derivedMap_eq_of_homotopy ht, Functor.map_zero]

/-- Maps out of the localized chain coproduct are determined by
their restrictions to all summands. -/
theorem localizedCoproduct_hom_ext {G : I → K} {Y : DerivedCategory C}
    (f g : (Q).obj (∐ G) ⟶ Y)
    (h : ∀ j, (Q).map (Sigma.ι G j) ≫ f = (Q).map (Sigma.ι G j) ≫ g) : f = g := by
  letI := Localization.essSurj Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  let e := (Q).objObjPreimageIso Y
  apply (cancel_mono e.inv).mp
  rw [← sub_eq_zero]
  obtain ⟨W, u, s, hs, he⟩ := DerivedCategory.left_fac ((f ≫ e.inv) - (g ≫ e.inv))
  haveI : IsIso ((Q).map s) := hs
  have hu : (Q).map u = 0 := sumMap_zero_of_each_zero u (by
    intro j
    apply (cancel_mono (inv ((Q).map s))).mp
    rw [Functor.map_comp, assoc, ← he, Preadditive.comp_sub, ← assoc, ← assoc, h j, sub_self,
      zero_comp])
  rw [he, hu, zero_comp]

/-- A family of derived maps out of the summands extends to the
localized chain coproduct. Each summand is first written as a right fraction. -/
theorem localizedCoproduct_exists_desc {G : I → K} {Y : DerivedCategory C}
    (f : ∀ j, (Q).obj (G j) ⟶ Y) :
    ∃ m : (Q).obj (∐ G) ⟶ Y, ∀ j, (Q).map (Sigma.ι G j) ≫ m = f j := by
  letI := Localization.essSurj Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  let e := (Q).objObjPreimageIso Y
  choose J s hs g hg using fun j => DerivedCategory.right_fac (f j ≫ e.inv)
  let u := Limits.Sigma.map s
  let v := Sigma.desc g
  letI : QuasiIso u := quasiIso_sigmaMap s
    (fun j => (DerivedCategory.isIso_Q_map_iff_quasiIso C (s j)).mp (hs j))
  refine ⟨inv ((Q).map u) ≫ (Q).map v ≫ e.hom, ?_⟩
  intro j
  letI : IsIso ((Q).map (s j)) := hs j
  have hc : (Q).map (s j) ≫ (Q).map (Sigma.ι G j) = (Q).map (Sigma.ι J j) ≫ (Q).map u := by
    rw [← Functor.map_comp, ← Functor.map_comp, sigmaMap_fac]
  apply (cancel_epi ((Q).map (s j))).mp
  rw [← assoc, hc, assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Sigma.ι_desc]
  have he := hg j
  rw [← cancel_mono e.inv, assoc, assoc, Iso.hom_inv_id, comp_id, he, IsIso.hom_inv_id_assoc]

/-- The image under localization of a chain coproduct is a coproduct
in the ordinary derived category when the coefficient coproducts are exact. -/
noncomputable def localizedCoproductIsColimit (G : I → K) :
    IsColimit (Cofan.mk ((Q).obj (∐ G)) (fun j => (Q).map (Sigma.ι G j))) := by
  classical
  let h (t : Cofan (fun j => (Q).obj (G j))) :=
    localizedCoproduct_exists_desc t.inj
  exact mkCofanColimit _ (fun t => (h t).choose)
    (fun t j => (h t).choose_spec j) (fun t m hm => localizedCoproduct_hom_ext m _
      (fun j => (hm j).trans ((h t).choose_spec j).symm))


/-- Localization preserves coproducts of any shape having exact
coproducts in the coefficient category. -/
theorem derivedQ_preservesCoproducts : PreservesColimitsOfShape (Discrete I) Q := by
  constructor
  intro F
  let G : I → K := F.obj ∘ Discrete.mk
  letI : PreservesColimit (Discrete.functor G) Q :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct G) (by
      let e := Discrete.compNatIsoDiscrete G Q
      refine IsColimit.ofIsoColimit
        ((IsColimit.precomposeHomEquiv e _).symm (localizedCoproductIsColimit G))
        (Cocones.ext (Iso.refl _) ?_)
      rintro ⟨j⟩
      simp [e])
  exact preservesColimit_of_iso_diagram Q Discrete.natIsoFunctor.symm

/-- Every family of the given shape has a coproduct in the ordinary
derived category. -/
theorem derived_hasCoproducts : HasCoproductsOfShape I (DerivedCategory C) := by
  constructor
  intro F
  letI := Localization.essSurj Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  let G : I → K := fun j => (Q).objPreimage (F.obj (Discrete.mk j))
  letI : HasColimit (Discrete.functor ((Q).obj ∘ G)) := ⟨⟨⟨_, localizedCoproductIsColimit G⟩⟩⟩
  exact hasColimit_of_iso (F := Discrete.functor ((Q).obj ∘ G))
    (Discrete.natIso fun j => ((Q).objObjPreimageIso (F.obj j)).symm)

end GLCFoundations
