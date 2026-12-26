import GLCJetCatData

/-! The two comparison functors act on underlying linear maps by the
identity. Both component isomorphisms use the proved object round trips. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Cat
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 230000

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (U : Atlas k R s A)

def integrate : Conn U ⥤ JetsObj U where
  obj X := ⟨X.base,build (cover U X.base) X.op⟩
  map {X Y} f := ⟨f.1,
    (build_horizontal (cover U X.base) (cover U Y.base) X.op Y.op f.1).mp f.2⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

def differentiate : JetsObj U ⥤ Conn U where
  obj X := ⟨X.base,extract (cover U X.base) X.system⟩
  map {X Y} f := ⟨f.1,
    (extract_horizontal (cover U X.base) (cover U Y.base) X.system Y.system f.1).mpr f.2⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

def unitAt (X : Conn U) : X ≅ (differentiate U).obj ((integrate U).obj X) where
  hom := ⟨LinearMap.id,h_id (extract_build (cover U X.base) X.op).symm⟩
  inv := ⟨LinearMap.id,h_id (extract_build (cover U X.base) X.op)⟩
  hom_inv_id := Subtype.ext rfl
  inv_hom_id := Subtype.ext rfl

def counitAt (X : JetsObj U) : (integrate U).obj ((differentiate U).obj X) ≅ X where
  hom := ⟨LinearMap.id,j_id U X.base (build_extract (cover U X.base) X.system)⟩
  inv := ⟨LinearMap.id,j_id U X.base (build_extract (cover U X.base) X.system).symm⟩
  hom_inv_id := Subtype.ext rfl
  inv_hom_id := Subtype.ext rfl

def unit : 𝟭 (Conn U) ≅ integrate U ⋙ differentiate U :=
  NatIso.ofComponents (unitAt U) (fun _ => Subtype.ext rfl)

def counit : differentiate U ⋙ integrate U ≅ 𝟭 (JetsObj U) :=
  NatIso.ofComponents (counitAt U) (fun _ => Subtype.ext rfl)

def equivalence : Conn U ≌ JetsObj U where
  functor := integrate U
  inverse := differentiate U
  unitIso := unit U
  counitIso := counit U
  functor_unitIso_comp _ := Subtype.ext rfl

theorem second_triangle (X : JetsObj U) :
    (unit U).hom.app ((differentiate U).obj X) ≫
      (differentiate U).map ((counit U).hom.app X) = 𝟙 _ :=
  Subtype.ext rfl

/-- The order-one test alone builds an arrow between supplied towers. -/
def ofFirst {X Y : JetsObj U} (f : X.base.M →ₗ[R] Y.base.M)
    (h : Square X.system Y.system f 1) : X ⟶ Y :=
  ⟨f,(all_iff_one (cover U X.base) (cover U Y.base) X.system Y.system f).mpr h⟩

theorem ofFirst_recovers {X Y : JetsObj U} (f : X ⟶ Y) :
    ofFirst U (X := X) (Y := Y) f.1 (f.2 1) = f := Subtype.ext rfl

end
end GLCJet.Tower.Cat
