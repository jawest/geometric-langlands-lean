import GLCAffineSpecMorphisms

/-!
# Descent for affine schemes presented by commutative algebras

The objects carry the actual double-overlap isomorphism, diagonal
and triple equations. Morphisms are scheme maps over Spec B with
the pullback compatibility square. The base is presented by the
opposite category of commutative A-algebras.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite
open GLCAffineOverlapScheme GLCAffineSpecRecognition GLCAffineSpecBraid
open GLCAffineCechAlgebra GLCAffineCechAlgebraConverse GLCAffineSpecEffectivity
open GLCAmitsurAlgebraCategory (Coact Base)

namespace GLCAffineSpecDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 500

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- A presented affine over Spec B with supplied geometric descent data. -/
structure Object where
  carrier : Type u
  [ring : CommRing carrier]
  [algA : Algebra A carrier]
  [algB : Algebra B carrier]
  [tower : IsScalarTower A B carrier]
  iso : OverIso A B carrier
  diagonal : sectionSecond A B carrier ≫ iso.val.hom = sectionFirst A B carrier
  cocycle : Cocycle A B carrier iso

attribute [instance] Object.ring Object.algA Object.algB Object.tower

variable {A B}

abbrev Object.space (X : Object A B) := Spec (CommRingCat.of X.carrier)
abbrev Object.proj (X : Object A B) : X.space ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B X.carrier))

@[ext] structure Hom (X Y : Object A B) where
  map : X.space ⟶ Y.space
  over : map ≫ Y.proj = X.proj
  comm : Compatible A B X.carrier Y.carrier X.iso Y.iso map over

instance objectCategory : Category (Object A B) where
  Hom := Hom
  id X := ⟨𝟙 _, Category.id_comp X.proj, by
    unfold Compatible
    rw [changeBase_id, changeBase_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.map ≫ g.map, by rw [Category.assoc, g.over, f.over], by
    have hf := f.comm
    have hg := g.comm
    unfold Compatible at *
    rw [changeBase_comp _ _ f.over _ g.over, changeBase_comp _ _ f.over _ g.over,
      ← Category.assoc, hf, Category.assoc, hg, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

/-- Geometric realization of a coaction. -/
def ofCoact (P : Coact A B) : Object A B where
  carrier := P.carrier
  iso := ⟨specTransition A B P.carrier P.datum, specTransition_fst A B P.carrier P.datum⟩
  diagonal := by
    apply (diagonal_iff A B P.carrier _).mpr
    rw [toAlgebra_specTransition]
    exact (transition_laws A B P.carrier P.datum).diagonal
  cocycle := specTransition_cocycle A B P.carrier P.datum

/-- Recover the coaction directly from the geometric laws. -/
def Object.coact (X : Object A B) : Coact A B :=
  ⟨X.carrier, toDatum A B X.carrier (toAlgebra A B X.carrier X.iso)
    (laws_of_geometry A B X.carrier X.iso X.diagonal X.cocycle)⟩

theorem realized_iso (X : Object A B) : (ofCoact X.coact).iso = X.iso := by
  let h := laws_of_geometry A B X.carrier X.iso X.diagonal X.cocycle
  change toScheme A B X.carrier (transition A B X.carrier
    (toDatum A B X.carrier (toAlgebra A B X.carrier X.iso) h)) = _
  rw [transition_toDatum, toScheme_toAlgebra]

theorem recognized_datum (P : Coact A B) : (ofCoact P).coact.datum = P.datum := by
  apply (datumEquiv A B P.carrier).injective
  apply Subtype.ext
  change transition A B P.carrier (toDatum A B P.carrier
    (toAlgebra A B P.carrier (ofCoact P).iso) _) = transition A B P.carrier P.datum
  rw [transition_toDatum]
  exact toAlgebra_specTransition A B P.carrier P.datum

variable {X Y Z : Object A B}

/-- Coordinates reverse a compatible arrow. -/
def coordinatesMap (f : X ⟶ Y) : Y.coact ⟶ X.coact where
  hom := onRings B X.carrier Y.carrier f.map f.over
  comm := by
    apply (compatible_iff A B X.carrier Y.carrier _ X.coact.datum Y.coact.datum).mp
    change Compatible A B X.carrier Y.carrier (ofCoact X.coact).iso (ofCoact Y.coact).iso
      (Spec.map (CommRingCat.ofHom (onRings B X.carrier Y.carrier f.map f.over).toRingHom)) _
    rw [realized_iso, realized_iso]
    exact (show ∀ (g : X.space ⟶ Y.space) (h : g ≫ Y.proj = X.proj), g = f.map →
        Compatible A B X.carrier Y.carrier X.iso Y.iso g h by
      intro g h hg
      subst g
      exact f.comm) _ _ (spec_onRings B X.carrier Y.carrier f.map f.over)

theorem spec_coordinatesMap (f : X ⟶ Y) :
    Spec.map (CommRingCat.ofHom (coordinatesMap f).hom.toRingHom) = f.map :=
  spec_onRings B X.carrier Y.carrier f.map f.over

/-- Apply Spec to a coaction-preserving homomorphism. -/
def specMap {P Q : Coact A B} (g : Q ⟶ P) : ofCoact P ⟶ ofCoact Q :=
  ⟨Spec.map (CommRingCat.ofHom g.hom.toRingHom), spec_over B P.carrier Q.carrier g.hom,
    (compatible_iff A B P.carrier Q.carrier g.hom P.datum Q.datum).mpr g.comm⟩

theorem coordinatesMap_specMap {P Q : Coact A B} (g : Q ⟶ P) :
    (coordinatesMap (specMap g)).hom = g.hom :=
  onRings_spec B P.carrier Q.carrier g.hom

variable (A B)

/-- Geometric realization, with the opposite variance on algebras. -/
def realize : (Coact A B)ᵒᵖ ⥤ Object A B where
  obj P := ofCoact P.unop
  map f := specMap f.unop
  map_id P := Hom.ext (Spec.map_id (CommRingCat.of P.unop.carrier))
  map_comp f g := Hom.ext (Spec.map_comp (CommRingCat.ofHom g.unop.hom.toRingHom)
    (CommRingCat.ofHom f.unop.hom.toRingHom))

/-- Recognize the geometry on coordinates, without choosing inverse images of objects. -/
def recognize : Object A B ⥤ (Coact A B)ᵒᵖ where
  obj X := op X.coact
  map f := (coordinatesMap f).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply GLCAmitsurAlgebraCategory.hom_ext
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Spec.preimage_id (R := CommRingCat.of X.carrier))) x
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply GLCAmitsurAlgebraCategory.hom_ext
    apply AlgHom.ext
    intro z
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.preimage_comp f.map g.map)) z

variable {A B}

/-- The round trip on coordinates is the identity on the underlying B-algebra. -/
def coordinateIso (P : Coact A B) : (ofCoact P).coact ≅ P :=
  have he : (ofCoact P).coact.linear = P.linear :=
    congrArg (GLCAmitsurAlgebra.linearDatum A B P.carrier) (recognized_datum P)
  { hom := ⟨AlgHom.id B P.carrier, by
      rw [he]
      exact GLCAmitsurRoundTrip.preserves_id A B P.linear⟩
    inv := ⟨AlgHom.id B P.carrier, by
      rw [he]
      exact GLCAmitsurRoundTrip.preserves_id A B P.linear⟩
    hom_inv_id := GLCAmitsurAlgebraCategory.hom_ext rfl
    inv_hom_id := GLCAmitsurAlgebraCategory.hom_ext rfl }

/-- The round trip on supplied data is the identity on the scheme, compatible
with its original transition. -/
def geometricIso (X : Object A B) : ofCoact X.coact ≅ X where
  hom := ⟨𝟙 X.space, Category.id_comp X.proj, by
    unfold Compatible
    erw [changeBase_id, changeBase_id, Category.comp_id, Category.id_comp, realized_iso]⟩
  inv := ⟨𝟙 X.space, Category.id_comp X.proj, by
    unfold Compatible
    erw [changeBase_id, changeBase_id, Category.comp_id, Category.id_comp, realized_iso]⟩
  hom_inv_id := Hom.ext (Category.id_comp _)
  inv_hom_id := Hom.ext (Category.id_comp _)

variable (A B)

/-- The two explicit comparisons are natural and obey the triangle identity. -/
def specEquivalence : (Coact A B)ᵒᵖ ≌ Object A B where
  functor := realize A B
  inverse := recognize A B
  unitIso := NatIso.ofComponents (fun P => (coordinateIso P.unop).op) (by
    intro P Q f
    apply Quiver.Hom.unop_inj
    apply GLCAmitsurAlgebraCategory.hom_ext
    exact (coordinatesMap_specMap f.unop).symm)
  counitIso := NatIso.ofComponents geometricIso (by
    intro X Y f
    apply Hom.ext
    change Spec.map (CommRingCat.ofHom (coordinatesMap f).hom.toRingHom) ≫ 𝟙 _ = 𝟙 _ ≫ f.map
    rw [spec_coordinatesMap, Category.comp_id, Category.id_comp])
  functor_unitIso_comp P := by
    apply Hom.ext
    change Spec.map (𝟙 (CommRingCat.of P.unop.carrier)) ≫ 𝟙 _ = 𝟙 _
    rw [Spec.map_id, Category.comp_id]

/-- Faithfully flat descent for this presentation of affine schemes. -/
def equivalence [Module.FaithfullyFlat A B] : (Base A)ᵒᵖ ≌ Object A B :=
  (GLCAmitsurAlgebraCategory.equivalence A B).op.trans (specEquivalence A B)

variable {A B}

/-- The equalizer computed from the supplied transition. -/
abbrev Object.fixedRing (X : Object A B) := descended A B X.carrier X.iso

abbrev Object.baseProj (X : Object A B) :=
  Spec.map (CommRingCat.ofHom (algebraMap A X.fixedRing))

/-- Restriction to the equalizer reverses the arrow. The recognized coaction
evaluates the transition on 1 ⊗ c, so the subalgebras agree definitionally. -/
def descendedMap (f : X ⟶ Y) : Y.fixedRing →ₐ[A] X.fixedRing :=
  GLCAmitsurAlgebraCategory.restrict (coordinatesMap f)

theorem descendedMap_apply (f : X ⟶ Y) (y : Y.fixedRing) :
    (descendedMap f y).val = (Spec.preimage f.map).hom y.val := rfl

/-- The descended map is the inverse functor on arrows, in coordinates. -/
theorem inverse_map [Module.FaithfullyFlat A B] (f : X ⟶ Y) :
    ((equivalence A B).inverse.map f).unop.hom = descendedMap f := rfl

theorem descended_over (f : X ⟶ Y) :
    Spec.map (CommRingCat.ofHom (descendedMap f).toRingHom) ≫ Y.baseProj = X.baseProj :=
  spec_over A X.fixedRing Y.fixedRing (descendedMap f)

/-- Under flatness the isomorphism recovering the original scheme is
natural for every compatible arrow. Spec reverses the restriction of
coordinates, so the map between the two pullbacks goes from X to Y. -/
theorem comparison_natural [Module.Flat A B] (f : X ⟶ Y) :
    f.map ≫ (comparisonIso A B Y.carrier Y.iso Y.diagonal Y.cocycle).hom =
      (comparisonIso A B X.carrier X.iso X.diagonal X.cocycle).hom ≫
        changeBase (cover A B) (Spec.map (CommRingCat.ofHom (descendedMap f).toRingHom))
          (descended_over f) := by
  apply pullback.hom_ext
  · rw [Category.assoc, comparisonIso_fst, Category.assoc, changeBase_fst, comparisonIso_fst]
    exact f.over
  · rw [Category.assoc, comparisonIso_snd, Category.assoc, changeBase_snd, ← Category.assoc,
      comparisonIso_snd]
    have h := spec_coordinatesMap f
    rw [← h, ← Spec.map_comp, ← Spec.map_comp]
    rfl


/-- The inverse counit is exactly the geometric recovery map after the
standard identification of the tensor spectrum with the fiber product. -/
theorem counit_comparison [Module.FaithfullyFlat A B] (P : Object A B) :
    ((equivalence A B).counitIso.inv.app P).map ≫ (pullbackSpecIso A B P.fixedRing).inv =
      (comparisonIso A B P.carrier P.iso P.diagonal P.cocycle).hom := by
  let a := GLCAmitsurAlgebra.recover A B P.carrier P.coact.datum
  change (𝟙 P.space ≫ Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ 𝟙 _) ≫ _ = _
  rw [Category.id_comp, Category.comp_id]
  change (GLCAffineSpecRecovery.specRecovery A B P.carrier P.coact.datum).hom = _
  apply pullback.hom_ext
  · exact (GLCAffineSpecRecovery.specRecovery_fst A B P.carrier P.coact.datum).trans
      (comparisonIso_fst A B P.carrier P.iso P.diagonal P.cocycle).symm
  · exact (GLCAffineSpecRecovery.specRecovery_snd A B P.carrier P.coact.datum).trans
      (comparisonIso_snd A B P.carrier P.iso P.diagonal P.cocycle).symm

end
end GLCAffineSpecDescent
