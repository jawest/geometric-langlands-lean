import GLCAmitsurShiftDerived
import GLCMappingSimplicial

/-! Actual normalized H₁ for inverse Dold–Kan on the good truncation
of the product of normalized semilinear word columns. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace GLCAmitsurShift
open GLCAmitsurRoof GLCAmitsurWord GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  DerivedCategory
attribute [local instance] HasDerivedCategory.standard
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
variable {A : Type u} [CommRing A]
variable {U V : ModuleCat.{u} A} (a : U ⟶ V)

variable (T : ZCh A)

variable (B : Type u) [CommRing B] [Algebra A B]

abbrev wordProduct := productHom B (portion (P a)) (portion T)
def simplicialWord : SimplicialObject (ModuleCat.{u} A) :=
  Abelian.DoldKan.Γ.obj ((wordProduct a T B).truncLE' ComplexShape.embeddingDownNat)
abbrev normalized := Abelian.DoldKan.N.obj (simplicialWord a T B)

def normalization (n : ℕ) :
    (normalized a T B).homology n ≅ (wordProduct a T B).homology (-(n : ℤ)) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) n).mapIso
    ((Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso.app
      ((wordProduct a T B).truncLE' ComplexShape.embeddingDownNat)) ≪≫
    GLCFoundations.goodTruncationHomologyIso _ n

variable {B} (ε : B →ₗ[A] A) (hε : ε 1 = 1)

def firstSlots (hε : ε 1 = 1) :
    ((normalized a T B).homology 1) ≃ₗ[A] slots a T :=
  ((normalization a T B 1 ≪≫
    (cohomologyIso (portion (P a)) (portion T) ε hε (-1)).symm ≪≫
    cycleIso a T).toLinearEquiv).trans (readCycles a T)

variable [Projective U] [Projective V] [Mono a] (hT : IsZero (T.X (-1)))

def firstDerived (hε : ε 1 = 1) (hT : IsZero (T.X (-1))) :
    ((normalized a T B).homology 1) ≃+ (Q.obj (quotientObject a) ⟶ (Q.obj T)⟦(-1:ℤ)⟧) where
  toEquiv := (firstSlots a T ε hε).toEquiv.trans (shiftHom a T hT)
  map_add' x y := by
    change shiftHom a T hT (firstSlots a T ε hε (x+y)) = _
    rw [map_add, shiftHom_add]
    rfl

theorem first_apply (v : slots a T) :
    firstDerived a T ε hε hT ((firstSlots a T ε hε).symm v) =
      (denominatorIso a).inv ≫ Q.map (liftSlot a T v) ≫
        ((Q.commShiftIso (-1:ℤ)).app T).hom := by
  change shiftHom a T hT (firstSlots a T ε hε ((firstSlots a T ε hε).symm v)) = _
  rw [LinearEquiv.apply_symm_apply, shiftHom_apply]

end
end GLCAmitsurShift
