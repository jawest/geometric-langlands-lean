import GLCSquareTotalCell

/-! # Move the minus sign across the middle biproduct -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex Simplicial SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SquareTotal
open CoherentNerve ConeRotation FiberCone
variable {k : Type u} [Field k]
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "K" => Ch k
variable {X A B Y : CochainComplex (ModuleCat.{u} k) ℤ}

def sign (L R : K) : L ⊞ R ⟶ L ⊞ R :=
  biprod.fst ≫ biprod.inl - biprod.snd ≫ biprod.inr

@[reassoc] theorem inl_sign : (biprod.inl : A ⟶ A ⊞ B) ≫ sign A B = biprod.inl := by
  simp [sign,comp_sub,← Category.assoc]

@[reassoc] theorem inr_sign : (biprod.inr : B ⟶ A ⊞ B) ≫ sign A B = -biprod.inr := by
  simp [sign,comp_sub,← Category.assoc]

theorem sign_sign (L R : K) : sign L R ≫ sign L R = 𝟙 _ := by
  apply biprod.hom_ext'
  · rw [inl_sign_assoc,inl_sign,Category.comp_id]
  rw [inr_sign_assoc,neg_comp,inr_sign,neg_neg,Category.comp_id]

variable {f : X ⟶ A} {g : X ⟶ B} {i : A ⟶ Y} {j : B ⟶ Y}
  (c : Cell f g i j)
local notation "p" => SignedSpan.signed f g
local notation "q" => SignedCospan.signed i j
local notation "s" => sign A B

theorem span_flip (f : X ⟶ A) (g : X ⟶ B) :
    SignedSpan.signed f g ≫ sign A B = f ≫ biprod.inl + g ≫ biprod.inr := by
  rw [SignedSpan.signed,sub_comp,Category.assoc,Category.assoc,inl_sign,inr_sign,comp_neg,sub_neg_eq_add]

theorem inl_diff (i : A ⟶ Y) (j : B ⟶ Y) :
    biprod.inl ≫ SignedCospan.signed i j = i := by
  simp [SignedCospan.signed,comp_sub,← Category.assoc]

theorem inr_diff (i : A ⟶ Y) (j : B ⟶ Y) :
    biprod.inr ≫ SignedCospan.signed i j = -j := by
  simp [SignedCospan.signed,comp_sub,← Category.assoc]

theorem Cell.boundary : δ (-1) 0 c.track = Cochain.ofHom (p ≫ s ≫ q) := by
  rw [Cell.track_d,← Category.assoc,span_flip,add_comp,Category.assoc,Category.assoc,
    inl_diff,inr_diff,comp_neg,← sub_eq_add_neg,Cochain.ofHom_sub]

def Cell.out : mappingCone p ⟶ Y := outMap p q s c.track c.boundary
def Cell.into : X ⟶ obj q := inMap p q s c.track c.boundary

theorem Cell.outL : SignedSpan.inclL f g ≫ c.out = i := by
  rw [SignedSpan.inclL,Cell.out,Category.assoc,out_inr,inl_sign_assoc,inl_diff]

theorem Cell.outR : SignedSpan.inclR f g ≫ c.out = j := by
  rw [SignedSpan.inclR,Cell.out,Category.assoc,out_inr,inr_sign_assoc,neg_comp,inr_diff,neg_neg]

theorem Cell.intoL : c.into ≫ SignedCospan.legL i j = f := by
  rw [SignedCospan.legL,Cell.into,← Category.assoc,in_π,span_flip]
  simp [add_comp]

theorem Cell.intoR : c.into ≫ SignedCospan.legR i j = g := by
  rw [SignedCospan.legR,Cell.into,← Category.assoc,in_π,span_flip]
  simp [add_comp]

theorem Cell.out_diag : SignedSpan.seamMap f g ≫ c.out = g ≫ j := by
  rw [SignedSpan.seamMap,Category.assoc,c.outR]

theorem Cell.into_diag : c.into ≫ SignedCospan.seamMap i j = g ≫ j := by
  rw [SignedCospan.seamMap,← Category.assoc,c.intoR]

def Cell.coneIso : mappingCone c.into ≅ (mappingCone c.out)⟦(-1 : ℤ)⟧ :=
  totalIso p q s (sign_sign A B) c.track c.boundary

theorem Cell.quasi : QuasiIso c.out ↔ QuasiIso c.into :=
  quasi_total p q s (sign_sign A B) c.track c.boundary

end GLCFoundations.SquareTotal
