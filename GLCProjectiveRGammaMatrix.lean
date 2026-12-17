import GLCProjectiveRGammaCone

/-! Track the pin's cone sign and the explicit differential in biproduct coordinates. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open CochainComplex
variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ}

open mappingCone Preadditive
variable (f : K ⟶ L)
def coordinates (i j : ℤ) (h : i+1 = j) : (mappingCone f).X i ≅ K.X j ⊞ L.X i where
  hom := biprod.lift ((fst f).1.v i j h) ((snd f).v i i (add_zero _))
  inv := biprod.desc ((inl f).v j i (by omega)) ((inr f).f i)
  hom_inv_id := by
    apply ext_to f i j h <;> simp [biprod.lift_desc, add_comp]
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp

theorem matrix (i j k : ℤ) (h : i+1 = j) (e : j+1 = k) :
    (mappingCone f).d i j ≫ (coordinates f j k e).hom =
      (coordinates f i j h).hom ≫
        biprod.lift (-(biprod.fst ≫ K.d j k)) (biprod.desc (f.f j) (L.d i j)) := by
  apply biprod.hom_ext
  · simp only [coordinates, Category.assoc, biprod.lift_fst, comp_neg,
      biprod.lift_fst_assoc, d_fst_v f i j k h e, neg_comp]
  · simp only [coordinates, Category.assoc, biprod.lift_snd, biprod.lift_desc,
      d_snd_v f i j h]

end
end GLC1.ProjectiveLine.Cartier.RGamma
