import GLCAmitsurDGSign
import GLCAmitsurSimplicialEquiv

/-! A strict retraction after good truncation and inverse Dold–Kan.
The forward map needs no functional. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof GLCFoundations
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurDG
variable {A : Type u} [CommRing A]
variable {L M T U : ZCh A}

open ComplexShape GLCAmitsurLong
attribute [local instance] read_iso

abbrev DK (A : Type u) [CommRing A] : ZCh A ⥤ GLCDKFree.SM A :=
  embeddingDownNat.truncLE'Functor _ ⋙ Abelian.DoldKan.Γ

abbrev dg (L T : ZCh A) : GLCDKFree.SM A :=
  (simplicialMapping A).obj (Opposite.op L,T)

def normal (K : ZCh A) (n : ℕ) :
    (Abelian.DoldKan.N.obj ((DK A).obj K)).homology n ≅ K.homology (-(n:ℤ)) :=
  (homologyFunctor (ModuleCat.{u} A) (down ℕ) n).mapIso
    ((Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso.app
      (K.truncLE' embeddingDownNat)) ≪≫ goodTruncationHomologyIso _ n

theorem normal_map {K J : ZCh A} (f : K ⟶ J) (n : ℕ) :
    homologyMap (Abelian.DoldKan.N.map ((DK A).map f)) n ≫ (normal J n).hom =
      (normal K n).hom ≫ homologyMap f (-(n:ℤ)) := by
  let p := truncLE'Map f embeddingDownNat
  let e := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso
  have h : Abelian.DoldKan.N.map ((DK A).map f) ≫ (e.app _).hom = (e.app _).hom ≫ p :=
    e.hom.naturality p
  dsimp only [normal, Iso.trans_hom, Functor.mapIso_hom]
  change homologyMap _ n ≫ homologyMap (e.app _).hom n ≫ _ =
    (homologyMap (e.app _).hom n ≫ _) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, h, homologyMap_comp, Category.assoc,
    Category.assoc, goodTruncationHomologyIso_naturality]
  rfl

variable {B : Type u} [CommRing B] [Algebra A B]
variable [T.IsStrictlyGE 0]

def forward (L T : ZCh A) [T.IsStrictlyGE 0] (B : Type u) [CommRing B] [Algebra A B] :
    linearHomComplex A L T ⟶ wordProduct L T B :=
  read L T ≫ inclusion (portion L) (portion T) B

def back (L T : ZCh A) [L.IsStrictlyGE 0] [T.IsStrictlyGE 0] (ε : B →ₗ[A] A) :
    wordProduct L T B ⟶ linearHomComplex A L T :=
  projection (portion L) (portion T) ε ≫ inv (read L T)

def embed (L T : ZCh A) [T.IsStrictlyGE 0] (B : Type u) [CommRing B] [Algebra A B] :
    dg L T ⟶ simplicialWord L T B := (DK A).map (forward L T B)

def project (L T : ZCh A) [L.IsStrictlyGE 0] [T.IsStrictlyGE 0] (ε : B →ₗ[A] A) :
    simplicialWord L T B ⟶ dg L T := (DK A).map (back L T ε)

theorem split (L T : ZCh A) [L.IsStrictlyGE 0] [T.IsStrictlyGE 0]
    (ε : B →ₗ[A] A) (hε : ε 1 = 1) :
    embed L T B ≫ project L T ε = 𝟙 _ := by
  rw [embed,project,← Functor.map_comp,forward,back,Category.assoc,← Category.assoc
    (inclusion _ _ _),retract _ _ ε hε,Category.id_comp,IsIso.hom_inv_id]
  exact (DK A).map_id _

theorem forward_natural [U.IsStrictlyGE 0] (f : M ⟶ L) (g : T ⟶ U)
    (B : Type u) [CommRing B] [Algebra A B] :
    (precompose (R := A) f ≫ postcompose g) ≫ forward M U B =
      forward L T B ≫ productChange (restrict f) (restrict g) B := by
  rw [forward,forward,Category.assoc (read _ _),inclusion_natural,← Category.assoc,
    read_natural,Category.assoc]

theorem embed_natural [U.IsStrictlyGE 0] (f : M ⟶ L) (g : T ⟶ U)
    (B : Type u) [CommRing B] [Algebra A B] :
    (DK A).map (precompose (R := A) f ≫ postcompose g) ≫ embed M U B =
      embed L T B ≫ (DK A).map (productChange (restrict f) (restrict g) B) := by
  rw [embed,embed,← Functor.map_comp,← Functor.map_comp,forward_natural]

variable [L.IsStrictlyGE 0]

theorem back_natural [M.IsStrictlyGE 0] [U.IsStrictlyGE 0] (f : M ⟶ L) (g : T ⟶ U)
    (ε : B →ₗ[A] A) :
    productChange (restrict f) (restrict g) B ≫ back M U ε =
      back L T ε ≫ (precompose f ≫ postcompose g) := by
  rw [back,back,← Category.assoc,projection_natural,Category.assoc,Category.assoc]
  congr 1
  rw [← cancel_mono (read M U),Category.assoc,IsIso.inv_hom_id,Category.comp_id,
    Category.assoc,read_natural,IsIso.inv_hom_id_assoc]

theorem project_natural [M.IsStrictlyGE 0] [U.IsStrictlyGE 0] (f : M ⟶ L) (g : T ⟶ U)
    (ε : B →ₗ[A] A) :
    (DK A).map (productChange (restrict f) (restrict g) B) ≫ project M U ε =
      project L T ε ≫ (DK A).map (precompose f ≫ postcompose g) := by
  rw [project,project,← Functor.map_comp,← Functor.map_comp,back_natural]

variable (L T) (ε : B →ₗ[A] A) (hε : ε 1 = 1)

def dgH (n : ℕ) :
    (Abelian.DoldKan.N.obj (dg L T)).homology n ≅ (normalized L T B).homology n :=
  normal (linearHomComplex A L T) n ≪≫
    (homologyFunctor (ModuleCat.{u} A) (up ℤ) (-(n:ℤ))).mapIso (asIso (read L T)) ≪≫
    cohomologyIso (portion L) (portion T) ε hε (-(n:ℤ)) ≪≫
    (normal (wordProduct L T B) n).symm

theorem dgH_map (n : ℕ) :
    homologyMap (Abelian.DoldKan.N.map (embed L T B)) n = (dgH L T ε hε n).hom := by
  have h := normal_map (forward L T B) n
  rw [forward,homologyMap_comp] at h
  rw [← cancel_mono (normal (wordProduct L T B) n).hom,embed,forward,h]
  dsimp only [dgH,Iso.trans_hom,Iso.symm_hom]
  rw [Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

include ε hε in
theorem embedded : QuasiIso (Abelian.DoldKan.N.map (embed L T B)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,dgH_map L T ε hε]
  infer_instance

end GLCAmitsurDG
