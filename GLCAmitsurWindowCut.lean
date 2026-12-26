import GLCAmitsurUnsplitDK

/-! A source tail and its inclusion. The termwise reverse is not used as a chain map. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurWindow
variable {A : Type u} [CommRing A]
variable (X Y : ZCh A)

open scoped ZeroObject
variable (b : ℤ)

def term (i : ℤ) : ModuleCat.{u} A := if b ≤ i then X.X i else 0

def on (i : ℤ) (h : b ≤ i) : term X b i ≅ X.X i :=
  eqToIso (if_pos h)

theorem off (i : ℤ) (h : i < b) : IsZero (term X b i) := by
  rw [term,if_neg (not_le.mpr h)]
  exact isZero_zero _

def incl (i : ℤ) : term X b i ⟶ X.X i :=
  if h : b ≤ i then (on X b i h).hom else 0

def take (i : ℤ) : X.X i ⟶ term X b i :=
  if h : b ≤ i then (on X b i h).inv else 0

theorem incl_take (i : ℤ) : incl X b i ≫ take X b i = 𝟙 _ := by
  by_cases h : b ≤ i
  · rw [incl,take,dif_pos h,dif_pos h,Iso.hom_inv_id]
  · exact (off X b i (by omega)).eq_of_src _ _

theorem take_incl (i : ℤ) (h : b ≤ i) : take X b i ≫ incl X b i = 𝟙 _ := by
  rw [incl,take,dif_pos h,dif_pos h,Iso.inv_hom_id]

def step (i : ℤ) := incl X b i ≫ X.d i (i+1) ≫ take X b (i+1)

theorem square (i : ℤ) :
    step X b i ≫ incl X b (i+1) = incl X b i ≫ X.d i (i+1) := by
  by_cases h : b ≤ i
  · rw [step,Category.assoc,Category.assoc,take_incl X b _ (by omega),Category.comp_id]
  · exact (off X b i (by omega)).eq_of_src _ _

def tail : ZCh A := CochainComplex.of (term X b) (step X b) (by
  intro i
  conv => lhs; rhs; unfold step
  rw [← Category.assoc,square,Category.assoc,← Category.assoc (X.d _ _),
    d_comp_d,zero_comp,comp_zero])

def ι : tail X b ⟶ X where
  f := incl X b
  comm' := by
    intro i j h
    change i+1=j at h
    subst j
    have ed : (tail X b).d i (i+1) = step X b i := CochainComplex.of_d _ _ _ _
    exact (square X b i).symm.trans (congrArg (· ≫ incl X b (i+1)) ed.symm)

theorem lower : (tail X b).IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact off X b

theorem upper (N : ℤ) [X.IsStrictlyLE N] : (tail X b).IsStrictlyLE N := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  by_cases h : b ≤ i
  · exact (X.isZero_of_isStrictlyLE N i hi).of_iso (on X b i h)
  · exact off X b i (by omega)

theorem projective (p : ∀ i, Projective (X.X i)) (i : ℤ) :
    Projective ((tail X b).X i) := by
  letI := p i
  refine ⟨fun {T U} f e _ => ⟨incl X b i ≫ Projective.factorThru (take X b i ≫ f) e, ?_⟩⟩
  rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, incl_take]
  exact Category.id_comp f

end GLCAmitsurWindow
