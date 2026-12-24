import GLCAmitsurBarScalar

/-! Degree-zero classes and functorial forgetting of stage linearity. -/
open CategoryTheory
namespace GLCAmitsurBarScalar
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (K : CochainComplex (ModuleCat.{u} A) ℤ)

abbrev segment := K.sc' (-1) 0 1

def cyIso : K.cycles 0 ≅ ModuleCat.of A (LinearMap.ker (segment K).g.hom) :=
  K.cyclesIsoSc' (-1) 0 1 (ComplexShape.prev_eq' _ (by decide))
    (ComplexShape.next_eq' _ (by decide)) ≪≫ (segment K).moduleCatCyclesIso

def hIso : K.homology 0 ≅ (segment K).moduleCatHomology :=
  K.homologyIsoSc' (-1) 0 1 (ComplexShape.prev_eq' _ (by decide))
    (ComplexShape.next_eq' _ (by decide)) ≪≫ (segment K).moduleCatHomologyIso

theorem cyIso_i : (cyIso K).inv ≫ K.iCycles 0 =
    ModuleCat.ofHom (LinearMap.ker (segment K).g.hom).subtype := by
  rw [cyIso, Iso.trans_inv, Category.assoc,
    HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  exact (segment K).moduleCatCyclesIso_inv_iCycles

theorem cyIso_π : (cyIso K).inv ≫ K.homologyπ 0 =
    (segment K).moduleCatHomologyπ ≫ (hIso K).inv := by
  rw [cyIso, hIso, Iso.trans_inv, Iso.trans_inv, Category.assoc,
    ← HomologicalComplex.π_homologyIsoSc'_inv, ← Category.assoc,
    ← Category.assoc, (segment K).moduleCatCyclesIso_inv_π]

theorem natural {K L : CochainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L)
    (x : LinearMap.ker (segment K).g.hom) (y : LinearMap.ker (segment L).g.hom)
    (h : f.f 0 x.val = y.val) :
    HomologicalComplex.homologyMap f 0 ((hIso K).inv ((segment K).moduleCatHomologyπ x)) =
      (hIso L).inv ((segment L).moduleCatHomologyπ y) := by
  have eq : HomologicalComplex.cyclesMap f 0 ((cyIso K).inv x) = (cyIso L).inv y := by
    apply (ModuleCat.mono_iff_injective (L.iCycles 0)).mp inferInstance
    rw [apply_comp_eq_comp (HomologicalComplex.cyclesMap_i f 0),
      apply_comp_eq (cyIso_i K), apply_comp_eq (cyIso_i L)]
    exact h
  rw [← apply_comp_eq_comp (cyIso_π K), ← apply_comp_eq_comp (cyIso_π L),
    apply_comp_eq_comp (HomologicalComplex.homologyπ_naturality f 0), eq]

theorem segment_eq (x y : LinearMap.ker (segment K).g.hom) :
    (hIso K).inv ((segment K).moduleCatHomologyπ x) =
      (hIso K).inv ((segment K).moduleCatHomologyπ y) ↔
    ∃ u : (segment K).X₁, (segment K).f u = x.val - y.val := by
  have hi := (ModuleCat.mono_iff_injective (hIso K).inv).mp inferInstance
  rw [hi.eq_iff]
  change (Submodule.Quotient.mk x :
    LinearMap.ker (segment K).g.hom ⧸ LinearMap.range (segment K).moduleCatToCycles) =
    Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u, congrArg Subtype.val h⟩
  · rintro ⟨u,h⟩
    exact ⟨u, Subtype.ext h⟩

variable {D E : SimplexCategory ⥤ Complex A} (R : Actions B D) (S : Actions B E)
variable (x : Family D E) (hx : coordinates x ∈ compatible R S)

def scalarPack (hx : coordinates x ∈ compatible R S) : layer R S 0 := ⟨pack x, hx⟩
def scalarCycle (hx : coordinates x ∈ compatible R S) : LinearMap.ker (differential R S 0) :=
  ⟨scalarPack R S x hx, Subtype.ext (show delta D E 0 (pack x) = 0 from (encode x).property)⟩

def forgetCycle (z : LinearMap.ker (differential R S 0)) : Cycles D E :=
  ⟨z.val.val, congrArg Subtype.val (show differential R S 0 z.val = 0 from z.property)⟩

/-- Every cycle of the restricted complex gives exactly the corresponding
normalized family with semilinear object, arrow and pair entries. -/
def familyEquiv : {x : Family D E // coordinates x ∈ compatible R S} ≃
    LinearMap.ker (differential R S 0) where
  toFun x := scalarCycle R S x.val x.property
  invFun z := ⟨decode (forgetCycle R S z), by
    change (encode (decode (forgetCycle R S z))).val.val ∈ compatible R S
    rw [encode_decode]
    exact z.val.property⟩
  left_inv x := Subtype.ext (decode_encode x.val)
  right_inv z := Subtype.ext (Subtype.ext
    (congrArg (fun u : Cycles D E => u.val) (encode_decode (forgetCycle R S z))))

def scalarClass (hx : coordinates x ∈ compatible R S) : (scalarBar R S).homology 0 :=
  (hIso (scalarBar R S)).inv ((segment (scalarBar R S)).moduleCatHomologyπ
    (scalarCycle R S x hx))

/-- Comparison via the map on actual homology, with no injectivity assumption. -/
theorem forget_class : HomologicalComplex.homologyMap (inclusion R S) 0
    (scalarClass R S x hx) = GLCAmitsurBarClass.classOf x :=
  natural (inclusion R S) (scalarCycle R S x hx) (encode x) rfl

theorem scalar_eq (y : Family D E) (hy : coordinates y ∈ compatible R S) :
    scalarClass R S x hx = scalarClass R S y hy ↔
    ∃ u : layer R S (-1), differential R S (-1) u =
      scalarPack R S x hx - scalarPack R S y hy := by
  exact segment_eq (scalarBar R S) (scalarCycle R S x hx) (scalarCycle R S y hy)

def Distinct (hx : coordinates x ∈ compatible R S) (y : Family D E) (hy : coordinates y ∈ compatible R S) : Prop :=
  scalarClass R S x hx ≠ scalarClass R S y hy

theorem distinct_of_forget (y : Family D E) (hy : coordinates y ∈ compatible R S)
    (h : GLCAmitsurBarClass.classOf x ≠ GLCAmitsurBarClass.classOf y) :
    Distinct R S x hx y hy := by
  intro e
  apply h
  rw [← forget_class R S x hx, ← forget_class R S y hy, e]

end
end GLCAmitsurBarScalar
