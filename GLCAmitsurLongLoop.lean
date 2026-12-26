import GLCAmitsurLowerNatural
import GLCMappingHOne

/-! Return normalized H₁ to strict H⁰ of the shifted target, functorially
in the source. No projectivity or bound above is needed for this part. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurLong
variable {A : Type u} [CommRing A]
open ComplexShape GLCAmitsurBounded
section
variable (L T : ZCh A) (B : Type u) [CommRing B] [Algebra A B]
abbrev wordProduct := productHom B (portion L) (portion T)
def simplicialWord : SimplicialObject (ModuleCat.{u} A) :=
  Abelian.DoldKan.Γ.obj ((wordProduct L T B).truncLE' ComplexShape.embeddingDownNat)
abbrev normalized := Abelian.DoldKan.N.obj (simplicialWord L T B)

def normalization (n : ℕ) :
    (normalized L T B).homology n ≅ (wordProduct L T B).homology (-(n : ℤ)) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) n).mapIso
    ((Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso.app
      ((wordProduct L T B).truncLE' ComplexShape.embeddingDownNat)) ≪≫
    GLCFoundations.goodTruncationHomologyIso _ n

end

variable {L M : ZCh A} (r : L ⟶ M) (T : ZCh A)
variable (B : Type u) [CommRing B] [Algebra A B]
abbrev preWords : wordProduct M T B ⟶ wordProduct L T B :=
  productChange (restrict r) (𝟙 (portion T)) B

def pre : simplicialWord M T B ⟶ simplicialWord L T B :=
  Abelian.DoldKan.Γ.map (truncLE'Map (preWords r T B) embeddingDownNat)

theorem pre_normalization (n : ℕ) :
    homologyMap (Abelian.DoldKan.N.map (pre r T B)) n ≫ (normalization L T B n).hom =
      (normalization M T B n).hom ≫ homologyMap (preWords r T B) (-(n:ℤ)) := by
  let p := truncLE'Map (preWords r T B) embeddingDownNat
  let e := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso
  have h : Abelian.DoldKan.N.map (pre r T B) ≫ (e.app _).hom = (e.app _).hom ≫ p :=
    e.hom.naturality p
  dsimp only [normalization, Iso.trans_hom, Functor.mapIso_hom]
  change homologyMap _ n ≫ homologyMap (e.app _).hom n ≫ _ =
    (homologyMap (e.app _).hom n ≫ _) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, h, homologyMap_comp, Category.assoc,
    Category.assoc, GLCFoundations.goodTruncationHomologyIso_naturality]
  rfl

variable {B} (ε : B →ₗ[A] A)

abbrev toStrict (L : ZCh A) (T : ZCh A) (ε : B →ₗ[A] A) :
    (normalized L T B).homology 1 ⟶ (strictHom (portion L) (portion T)).homology (-1) :=
  (normalization L T B 1).hom ≫ homologyMap (projection (portion L) (portion T) ε) (-1)

theorem pre_toStrict :
    homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1 ≫ toStrict L T ε =
      toStrict M T ε ≫ homologyMap (act r T) (-1) := by
  rw [toStrict, toStrict, ← Category.assoc, pre_normalization, Category.assoc, Category.assoc]
  congr 1
  change homologyMap _ (-1) ≫ _ = _
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => homologyMap f (-1))
    (projection_natural (restrict r) (𝟙 (portion T)) ε)


variable (hε : ε 1 = 1) (h₁ : IsZero (T.X (-1)))

def coordinates (L T : ZCh A) (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h₁ : IsZero (T.X (-1))) :
    (normalized L T B).homology 1 ≅ (strictHom (portion L) (down T)).homology 0 :=
  normalization L T B 1 ≪≫ (cohomologyIso (portion L) (portion T) ε hε (-1)).symm ≪≫
    (lowerH L T h₁).symm

theorem natural :
    homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1 ≫ (coordinates L T ε hε h₁).hom =
    (coordinates M T ε hε h₁).hom ≫ homologyMap (act r (T⟦(-1:ℤ)⟧)) 0 := by
  dsimp only [coordinates, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc (normalization L T B 1).hom, ← Category.assoc (normalization M T B 1).hom]
  change homologyMap _ 1 ≫ toStrict L T ε ≫ (lowerH L T h₁).inv =
    (toStrict M T ε ≫ (lowerH M T h₁).inv) ≫ _
  rw [← Category.assoc,pre_toStrict,Category.assoc,lowerH_natural]
  simp only [toStrict,Category.assoc]

def realize (ε : B →ₗ[A] A) (hε : ε 1 = 1) {T : ZCh A} (h₁ : IsZero (T.X (-1)))
    (f : L ⟶ T⟦(-1:ℤ)⟧) : (normalized L T B).homology 1 :=
  (coordinates L T ε hε h₁).inv (strictClass (restrict f))

theorem cancel_inv {D E : ModuleCat.{u} A} (e : D ≅ E) (x : E) :
    e.hom (e.inv x) = x := GLCAmitsurAugmentation.apply_comp_eq e.inv_hom_id x

theorem read_realize (f : L ⟶ T⟦(-1:ℤ)⟧) :
    (coordinates L T ε hε h₁).hom (realize ε hε h₁ f) = strictClass (restrict f) :=
  cancel_inv (coordinates L T ε hε h₁) (strictClass (restrict f))

theorem realize_surjective [L.IsStrictlyGE 0] :
    Function.Surjective (realize (L := L) ε hε h₁) := by
  intro x
  obtain ⟨f,h⟩ := strict_surjective (X := portion L) (Y := down T)
    ((coordinates L T ε hε h₁).hom x)
  refine ⟨prolong f,?_⟩
  apply (ModuleCat.mono_iff_injective (coordinates L T ε hε h₁).hom).mp inferInstance
  rw [read_realize,restrict_prolong,h]

theorem realize_natural (f : M ⟶ T⟦(-1:ℤ)⟧) :
    homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1 (realize ε hε h₁ f) =
      realize ε hε h₁ (r ≫ f) := by
  apply (ModuleCat.mono_iff_injective (coordinates L T ε hε h₁).hom).mp inferInstance
  rw [GLCAmitsurAugmentation.apply_comp_eq_comp (natural r T ε hε h₁),read_realize,
    read_realize,strict_natural]

/-- The incoming relation uses an actual column of degree −2. -/
theorem realize_eq (f g : L ⟶ T⟦(-1:ℤ)⟧) :
    realize ε hε h₁ f = realize ε hε h₁ g ↔
      ∃ u : strictPart (portion L) (portion T) (-2),
        vertical (oddD (-2)) u.val =
          (lower (portion L) T 0 (diagonalCycle (restrict g)).val).val -
          (lower (portion L) T 0 (diagonalCycle (restrict f)).val).val := by
  rw [realize,realize, (ModuleCat.mono_iff_injective (coordinates L T ε hε h₁).inv).mp
    inferInstance |>.eq_iff,strictClass,strictClass,GLCAmitsurBarScalar.segment_eq]
  have key (x : strictPart (portion L) (down T) (-1)) :
      (strictHom (portion L) (down T)).d (-1) 0 x =
        (diagonalCycle (restrict f)).val - (diagonalCycle (restrict g)).val ↔
        vertical (oddD (-2)) (lower (portion L) T (-1) x).val =
          (lower (portion L) T 0 (diagonalCycle (restrict g)).val).val -
          (lower (portion L) T 0 (diagonalCycle (restrict f)).val).val := by
    let F := lower (portion L) T 0
    have inj : Function.Injective F :=
      (ModuleCat.mono_iff_injective (lowerIso (portion L) T h₁ 0).hom).mp inferInstance
    change (strictHom (portion L) (down T)).d (-1) (-1+1) x = _ ↔ _
    rw [strict_d, ← inj.eq_iff, map_sub, Subtype.ext_iff]
    change (lower (portion L) T (-1+1) (strictStep _ _ _ x)).val = _ ↔ _
    rw [lower_vertical _ _ h₁]
    change -_ = (F (diagonalCycle (restrict f)).val).val - (F (diagonalCycle (restrict g)).val).val ↔ _
    rw [neg_eq_iff_eq_neg, neg_sub]
    rfl
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_, (key x).mp h⟩
  · rintro ⟨u,h⟩
    have sur : Function.Surjective (lower (portion L) T (-1)) :=
      (ModuleCat.epi_iff_surjective (lowerIso (portion L) T h₁ (-1)).hom).mp inferInstance
    obtain ⟨x,hx⟩ := sur u
    refine ⟨x,(key x).mpr ?_⟩
    change lower (portion L) T (-1) x = u at hx
    rw [hx]
    exact h

end GLCAmitsurLong
