import GLCBKNatural

/-! # Comparison with the chosen strict limit and product in simplicial sets -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {k : Type u} [Field k] (T X : CochainComplex (ModuleCat.{u} k) ℤ)
variable {m n t : SimplexCategoryᵒᵖ}

theorem stage_kan (s : Idx X) : SSet.KanComplex ((spaces T X).obj s) :=
  mappingModule_kan k ((stages X).obj s.unop) T

def strictIso : whole T X ≅ limit (spaces T X) :=
  (towerSpaceLimit T X).conePointUniqueUpToIso (limit.isLimit _)

theorem strict_π (s : Idx X) :
    (strictIso T X).hom ≫ limit.π (spaces T X) s = (strictCone T X).π.app s :=
  limit.lift_π (strictCone T X) s

abbrev canonical := augment (limit.cone (spaces T X))

theorem canonical_natural {B : CochainComplex (ModuleCat.{u} k) ℤ} (f : T ⟶ B) :
    canonical T X ≫ change (postStages T X f) = limMap (postStages T X f) ≫ canonical B X :=
  augment_natural (limit.cone (spaces T X)) (limit.cone (spaces B X))
    (postStages T X f) (limMap (postStages T X f)) (fun i => (limMap_π _ i).symm)

theorem strict_augmentation : (strictIso T X).hom ≫ canonical T X = forward T X := by
  have h := augment_natural (strictCone T X) (limit.cone (spaces T X))
    (𝟙 (spaces T X)) (strictIso T X).hom (fun i => by
      change _ ≫ 𝟙 _ = _ ≫ limit.π _ i
      rw [comp_id,strict_π])
  refine h.symm.trans ?_
  have e : change (𝟙 (spaces T X)) = 𝟙 _ := by
    apply NatTrans.ext
    funext n x
    exact comp_id (show domain (Idx X) n ⟶ spaces T X from x)
  rw [e,comp_id]

def fromEnd : total T X ⟶ limit (spaces T X) := back T X ≫ (strictIso T X).hom

theorem strict_comparison :
    canonical T X ≫ fromEnd T X = 𝟙 _ ∧
    endpoint (total T X) 0 ≫ cylinder T X = 𝟙 _ ∧
    endpoint (total T X) 1 ≫ cylinder T X = fromEnd T X ≫ canonical T X := by
  refine ⟨?_,cylinder_zero T X,?_⟩
  · rw [← cancel_epi (strictIso T X).hom,← assoc,strict_augmentation,fromEnd,← assoc,
      forward_back,id_comp]
    exact (comp_id (strictIso T X).hom).symm
  · rw [fromEnd,assoc,strict_augmentation,cylinder_one]

def coordFan : Fan (coord T X) := Fan.mk (whole T X) (proj T X)

def coordLimit : IsLimit (coordFan T X) := by
  let l := forgetLimit (familyLimit T (P := cell X) (q := fieldBasisCofan (basis X))
    (fieldBasisCofanIsColimit (basis X)))
  refine mkFanLimit (coordFan T X) (fun s => l.lift
    { pt := s.pt, π := Discrete.natTrans (fun j => s.proj j.as) }) ?_ ?_
  · intro s j
    exact l.fac { pt := s.pt, π := Discrete.natTrans (fun i => s.proj i.as) } ⟨j⟩
  · intro s f h
    refine l.uniq { pt := s.pt, π := Discrete.natTrans (fun i => s.proj i.as) } f ?_
    intro j
    exact h j.as

def product : whole T X ≅ ∏ᶜ coord T X :=
  (coordLimit T X).conePointUniqueUpToIso (productIsProduct _)

theorem product_proj (j : vectors X) :
    (product T X).hom ≫ Pi.π (coord T X) j = proj T X j :=
  (productIsProduct (coord T X)).fac (coordFan T X) ⟨j⟩

def intoEnd : ∏ᶜ coord T X ⟶ total T X := (product T X).inv ≫ forward T X
def toProduct : total T X ⟶ ∏ᶜ coord T X := back T X ≫ (product T X).hom

theorem product_comparison :
    intoEnd T X ≫ toProduct T X = 𝟙 _ ∧
    endpoint (total T X) 0 ≫ cylinder T X = 𝟙 _ ∧
    endpoint (total T X) 1 ≫ cylinder T X = toProduct T X ≫ intoEnd T X := by
  refine ⟨?_,cylinder_zero T X,?_⟩
  · rw [intoEnd,toProduct,assoc,← assoc (forward _ _),forward_back,id_comp,Iso.inv_hom_id]
  · rw [intoEnd,toProduct,assoc,Iso.hom_inv_id_assoc,cylinder_one]

end GLCFoundations.FieldStages.BK
