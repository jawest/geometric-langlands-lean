import GLCAffineFractions
import GLCAffineCechCategory
import GLCProjectiveLineLogClass
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import GLCRankOneTensor
import Mathlib.CategoryTheory.Core
import GLCInvariantRank
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! Ordinary affine descent with no supplied module presentations.
We keep the intrinsic fraction criterion on the two affine sheaves and
use the geometric transition on the actual two pullbacks. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineFractions GLCAffineTildeLocalQuotient GLCAffineTildeHomEquiv
open GLCAffineOverlapScheme GLCSchemeModulePullback GLCAffinePullbackTower
open GLCAffineTripleSheaf GLCAffineTripleOverlap GLCAffineCechCategory

namespace GLCAffineCechIntrinsic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 420000
set_option maxRecDepth 400
set_option quotPrecheck false

section Transport
variable {X Y Z : Scheme.{u}} {q : X ⟶ Y} {f g : Y ⟶ Z} {f' g' : X ⟶ Z}
    {M N : Z.Modules}

private def reframe (e : M ≅ N) (t : (pull f).obj N ≅ (pull g).obj N) :
    (pull f).obj M ≅ (pull g).obj M :=
  (pull f).mapIso e ≪≫ t ≪≫ ((pull g).mapIso e).symm

private theorem transport_change (a : q ≫ f = f') (b : q ≫ g = g')
    (e : M ≅ N) (t : (pull f).obj N ≅ (pull g).obj N) :
    transportPair a b (reframe e t) = reframe e (transportPair a b t) := by
  have u : ((pullAlong a).app M).symm ≪≫ (pull q).mapIso ((pull f).mapIso e) =
      (pull f').mapIso e ≪≫ ((pullAlong a).app N).symm :=
    Iso.ext ((pullAlong a).inv.naturality e.hom).symm
  have v : ((pull q).mapIso ((pull g).mapIso e)).symm ≪≫ (pullAlong b).app M =
      (pullAlong b).app N ≪≫ ((pull g').mapIso e).symm :=
    Iso.ext ((pullAlong b).hom.naturality e.inv)
  simp only [transportPair, reframe, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc]
  rw [← Iso.trans_assoc, u, v, Iso.trans_assoc]

end Transport

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- A full subcategory of actual module sheaves, without presentation data. -/
abbrev Affine := InducedCategory _
  (Subtype.val : {F : (Spec (CommRingCat.of A)).Modules // Fractions F} → _)

local notation "L" => pull (first A B)
local notation "R" => pull (second A B)

/-- The geometric triangle on any module sheaf upstairs. -/
def Triangle {F : (Spec (CommRingCat.of B)).Modules} (t : (L).obj F ≅ (R).obj F) : Prop :=
  transportPair (q := pair₁₂ A B) (f := first A B) (g := second A B) rfl rfl t ≪≫
      transportPair (pair₂₃_first A B) (pair₂₃_second A B) t =
    transportPair (pair₁₃_first A B) (pair₁₃_second A B) t

theorem triangle_change {M N : (Spec (CommRingCat.of B)).Modules} (e : M ≅ N)
    (t : (L).obj N ≅ (R).obj N) (h : Triangle A B t) :
    Triangle A B ((L).mapIso e ≪≫ t ≪≫ ((R).mapIso e).symm) := by
  change Triangle A B (reframe e t)
  unfold Triangle at *
  rw [transport_change, transport_change, transport_change]
  simp only [reframe, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← Iso.trans_assoc _ (transportPair (pair₂₃_first A B) (pair₂₃_second A B) t), h]

/-- Only a sheaf, the intrinsic criterion, and a geometric cocycle. -/
structure Matching where
  sheaf : (Spec (CommRingCat.of B)).Modules
  localizes : Fractions sheaf
  t : (L).obj sheaf ≅ (R).obj sheaf
  law : Triangle A B t

instance matchingCategory : Category (Matching A B) where
  Hom X Y := {f : X.sheaf ⟶ Y.sheaf // (L).map f ≫ Y.t.hom = X.t.hom ≫ (R).map f}
  id X := ⟨𝟙 _, by rw [(L).map_id, (R).map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.val ≫ g.val, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.property, ← Category.assoc,
      f.property, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Forget the upstairs presentation without changing the transition or arrows. -/
def forgetCover : Descent A B ⥤ Matching A B where
  obj X := ⟨tilde X.M, of_presentation _ (Iso.refl (tilde X.M)), X.t, X.law⟩
  map f := f

local notation "P[" Z "]" => presentation (Matching.sheaf Z) (Matching.localizes Z)

/-- Put the cocycle on the associated sheaf of the actual global sections.
The action of A is the restriction of scalars along A → B. -/
def recover (X : Matching A B) : Descent A B := by
  letI : Module A (Global X.sheaf) := Module.compHom _ (algebraMap A B)
  letI : IsScalarTower A B (Global X.sheaf) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ⟨Global X.sheaf, reframe P[X] X.t, triangle_change A B P[X] X.t X.law⟩

/-- Evaluation intertwines the transitions, in both directions. -/
def recoverIso (X : Matching A B) : (forgetCover A B).obj (recover A B X) ≅ X where
  hom := ⟨(P[X]).hom, by
    change (L).map (P[X]).hom ≫ X.t.hom =
      (reframe P[X] X.t).hom ≫ (R).map (P[X]).hom
    simp only [reframe, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, ← Functor.mapIso_hom, Iso.inv_hom_id, Category.comp_id]⟩
  inv := ⟨(P[X]).inv, by
    change (L).map (P[X]).inv ≫ (reframe P[X] X.t).hom =
      X.t.hom ≫ (R).map (P[X]).inv
    simp only [reframe, Iso.trans_hom, Iso.symm_hom, ← Functor.mapIso_inv,
      Iso.inv_hom_id_assoc]⟩
  hom_inv_id := Subtype.ext (P[X]).hom_inv_id
  inv_hom_id := Subtype.ext (P[X]).inv_hom_id

/-- Recover the canonical presentation downstairs as well. -/
def forgetBase : Associated A ⥤ Affine A where
  obj M := ⟨tilde (show ModuleCat A from M), of_presentation _ (Iso.refl _)⟩
  map f := f

def baseEquiv : Associated A ≌ Affine A :=
  GLCAffineCechCategory.chosen (forgetBase A) { preimage := fun f => f }
    (fun M => Global (Subtype.val M))
    (fun M => InducedCategory.isoMk (presentation (Subtype.val M) (Subtype.property M)))

def coverEquiv : Descent A B ≌ Matching A B :=
  GLCAffineCechCategory.chosen (forgetCover A B) { preimage := fun f => f }
    (recover A B) (recoverIso A B)

/-- Effective ordinary descent for actual sheaves passing the fraction
criterion, with no modules, frames or coactions in the input. -/
def equivalence [Module.FaithfullyFlat A B] : Affine A ≌ Matching A B :=
  (baseEquiv A).symm.trans ((GLCAffineCechCategory.equivalence A B).trans (coverEquiv A B))

theorem recover_map {X Y : Matching A B} (f : X ⟶ Y) :
    ((coverEquiv A B).inverse.map f).val =
      (GLCAffineTildeFunctor.tildeFunctor B).map (globalMap f.val) := by
  change (P[X]).hom ≫ f.val ≫ (P[Y]).inv = _
  rw [← Category.assoc, ← GLCAffineFractions.natural X.sheaf X.localizes Y.localizes f.val,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Underlying scheme module sheaf downstairs. -/
def baseSheaf : Affine A ⥤ (Spec (CommRingCat.of A)).Modules :=
  inducedFunctor (Subtype.val : {F : (Spec (CommRingCat.of A)).Modules // Fractions F} → _)

/-- Underlying scheme module sheaf upstairs. -/
def coverSheaf : Matching A B ⥤ (Spec (CommRingCat.of B)).Modules where
  obj X := X.sheaf
  map f := f.val

local notation "E" => baseEquiv A
local notation "π" => cover A B
local notation "til" => inducedFunctor (GLCAffineTildeFunctor.tildeFunctor A).obj

private def readBase : baseSheaf A ≅ (E).inverse ⋙ til :=
  isoWhiskerRight (E).counitIso.symm (baseSheaf A)

variable [Module.FaithfullyFlat A B]
local notation "G" => GLCAffineCechIntrinsic.equivalence A B

/-- Components of the pullback comparison via the canonical presentation. -/
def comparisonAt (M : Affine A) :=
  (pull π).mapIso ((readBase A).app M) ≪≫
    (GLCAffineCechCategory.comparison A B).app ((E).inverse.obj M)

/-- The functor on actual sheaves is naturally the actual scheme pullback. -/
def comparison : baseSheaf A ⋙ pull π ≅ (G).functor ⋙ coverSheaf A B :=
  NatIso.ofComponents (fun M => comparisonAt A B M) (by
    intro M N f
    exact (isoWhiskerRight (readBase A) (pull π) ≪≫
      isoWhiskerLeft (E).inverse (GLCAffineCechCategory.comparison A B)).hom.naturality f)

section
omit [Module.FaithfullyFlat A B]
private theorem sndBase : second A B ≫ π = cover A (B ⊗[A] B) :=
  specTower («R» := A) (S := B) (T := GLCAffineOverlapModule.RightRing A B)

private theorem fstBase : first A B ≫ π = cover A (B ⊗[A] B) :=
  (GLCAffineOverlapScheme.isPullback A B).w.trans (sndBase A B)

/-- The canonical Čech identification through the common composite. -/
def geometric (K : (Spec (CommRingCat.of A)).Modules) :
    (L).obj ((pull π).obj K) ≅ (R).obj ((pull π).obj K) :=
  (pullAlong (fstBase A B)).app K ≪≫ ((pullAlong (sndBase A B)).app K).symm

private theorem geometric_natural {M N : (Spec (CommRingCat.of A)).Modules} (e : M ≅ N) :
    (L).mapIso ((pull π).mapIso e) ≪≫ geometric A B N =
      geometric A B M ≪≫ (R).mapIso ((pull π).mapIso e) :=
  Iso.ext ((pullAlong (fstBase A B) ≪≫ (pullAlong (sndBase A B)).symm).hom.naturality e.hom)

end

omit [Module.FaithfullyFlat A B] in
private theorem geometric_forward (N : Associated A) :
    (L).mapIso ((GLCAffineCechCategory.comparison A B).app N) ≪≫ ((forward A B).obj N).t =
      geometric A B ((til).obj N) ≪≫
        (R).mapIso ((GLCAffineCechCategory.comparison A B).app N) :=
  GLCAffineCechCategory.comparison_transition A B N

private theorem paste {V W U : Type*} [Category V] [Category W] [Category U]
    (J : V ⥤ W) (P Q : W ⥤ U) {M N : V} {H : W} (e : M ≅ N) (c : J.obj N ≅ H)
    {α : P.obj (J.obj M) ≅ Q.obj (J.obj M)} {β : P.obj (J.obj N) ≅ Q.obj (J.obj N)}
    {γ : P.obj H ≅ Q.obj H}
    (h : P.mapIso (J.mapIso e) ≪≫ β = α ≪≫ Q.mapIso (J.mapIso e))
    (k : P.mapIso c ≪≫ γ = β ≪≫ Q.mapIso c) :
    P.mapIso (J.mapIso e ≪≫ c) ≪≫ γ = α ≪≫ Q.mapIso (J.mapIso e ≪≫ c) := by
  rw [Functor.mapIso_trans, Functor.mapIso_trans, Iso.trans_assoc, k,
    ← Iso.trans_assoc, h, Iso.trans_assoc]

omit [Module.FaithfullyFlat A B] in
theorem comparison_transition (M : Affine A) :
    (L).mapIso (comparisonAt A B M) ≪≫ ((forward A B).obj ((E).inverse.obj M)).t =
      geometric A B ((baseSheaf A).obj M) ≪≫ (R).mapIso (comparisonAt A B M) := by
  have u := paste (pull π) L R ((readBase A).app M)
    ((GLCAffineCechCategory.comparison A B).app ((E).inverse.obj M))
    (geometric_natural A B ((readBase A).app M))
    (geometric_forward A B ((E).inverse.obj M))
  exact u

end
end GLCAffineCechIntrinsic

/-!
# Ordinary affine QCoh and faithfully flat descent

Use two free epimorphisms to present an associated sheaf on the terminal
slice. The converse is affine slice recognition in GLCAffineFractions.
The two descriptions then agree on objects and keep the same sheaf maps
and geometric triangles. See Stacks Project, Tags 01I7 and 023R.
-/

namespace GLCAffineQCoh
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeFunctor GLCAffineCokernel GLCAffineFractions
open GLCAffineSlice GLCAffineCechIntrinsic
noncomputable section
universe u
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 650
set_option quotPrecheck false

section Free
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- One generator for each element, in the coproduct model used by freeIso. -/
def onto : freeModule R M ⟶ M :=
  Sigma.desc (fun x : M => ModuleCat.ofHom (LinearMap.toSpanSingleton R M x))

instance onto_epi : Epi (onto M) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  refine ⟨(Sigma.ι (fun _ : M => ModuleCat.of R R) x) (1 : R), ?_⟩
  change (Sigma.ι _ x ≫ onto M) (1 : R) = x
  rw [onto, Sigma.ι_desc]
  exact one_smul R x

end Free

/-- The first two free covers exhibit an algebraic cokernel. -/
def freeColimit {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    IsColimit (CokernelCofork.ofπ (onto M)
      (f := onto (kernel (onto M)) ≫ kernel.ι (onto M))
      (by rw [Category.assoc, kernel.condition, comp_zero])) := by
  refine CokernelCofork.IsColimit.ofπ' _ _ ?_
  intro N f hf
  have z : kernel.ι (onto M) ≫ f = 0 := by
    rw [← cancel_epi (onto (kernel (onto M))), comp_zero, ← Category.assoc]
    exact hf
  exact ⟨Abelian.epiDesc _ f z, Abelian.comp_epiDesc _ f z⟩

private theorem covers_kernel {C : Type (u+1)} [Category.{u} C] [Abelian C]
    {R : Type u} [CommRing R] (T : ModuleCat.{u} R ⥤ C)
    [T.PreservesZeroMorphisms] [PreservesColimitsOfSize.{0,0} T] (M : ModuleCat.{u} R) :
    ∃ d : T.obj (freeModule R ↥(kernel (onto M))) ⟶ kernel (T.map (onto M)), Epi d := by
  let c := CokernelCofork.ofπ (onto M)
    (f := onto (kernel (onto M)) ≫ kernel.ι (onto M))
    (by rw [Category.assoc, kernel.condition, comp_zero])
  let S := ShortComplex.mk _ _ (c.map_condition T)
  have b := S.exact_of_g_is_cokernel (c.mapIsColimit (freeColimit M) T)
  exact ⟨_, S.exact_iff_epi_kernel_lift.mp b⟩

section Sheaf
variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {O : Sheaf J RingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrp.{u}]
  [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrp.{u})]

private def gens {N : SheafOfModules.{u} O} {I : Type u}
    (f : SheafOfModules.free I ⟶ N) [Epi f] : N.GeneratingSections where
  I := I
  s := N.freeHomEquiv f
  epi := by rw [Equiv.symm_apply_apply]; infer_instance

/-- Produce the two generating families of a Mathlib presentation from
a colimit-preserving functor that carries free modules to free sheaves. -/
def present {R : Type u} [CommRing R] (T : ModuleCat.{u} R ⥤ SheafOfModules.{u} O)
    [T.PreservesZeroMorphisms] [PreservesColimitsOfSize.{0,0} T]
    (e : ∀ I : Type u, T.obj (freeModule R I) ≅ SheafOfModules.free I)
    (M : ModuleCat.{u} R) {F : SheafOfModules.{u} O} (b : T.obj M ≅ F) : F.Presentation := by
  let p := T.map (onto M)
  let g := gens ((e M).inv ≫ p ≫ b.hom)
  refine ⟨g, ?_⟩
  have w : p ≫ b.hom = (e M).hom ≫ g.π := by
    change p ≫ b.hom = (e M).hom ≫ F.freeHomEquiv.symm (F.freeHomEquiv _)
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  let k := kernel.mapIso p g.π (e M) b w
  let d := (covers_kernel T M).choose
  haveI : Epi d := (covers_kernel T M).choose_spec
  exact gens ((e _).inv ≫ d ≫ k.hom)

end Sheaf

section Top
/-- The whole-space slice and the original site have equivalent module
categories. Its inverse is definitionally restriction to the top slice. -/
def topEquiv (X : Scheme.{u}) :
    SheafOfModules.{u} (X.ringCatSheaf.over ⊤) ≌ X.Modules :=
  sliceEquivalence (𝟙 X) le_top (Scheme.Hom.opensRange_of_isIso _).ge

attribute [local instance] Types.instFunLike Types.instConcreteCategory
set_option synthInstance.maxHeartbeats 300000
variable {R : Type u} [CommRing R]
local notation "X₀" => Spec (CommRingCat.of R)
local notation "E" => topEquiv (X₀)

def freeTop (I : Type u) :
    (E).inverse.obj (tilde (freeModule R I)) ≅
      SheafOfModules.free (R := (X₀).ringCatSheaf.over ⊤) I :=
  (E).inverse.mapIso (freeIso I ≪≫ freeTransport (𝟙 (X₀)) le_top I) ≪≫
    ((E).unitIso.app _).symm

/-- The one-member cover by the terminal open supplies the required local
presentation. In particular this does not assume any prior QCoh instance. -/
theorem of_iso {M : ModuleCat.{u} R} {F : (Spec (CommRingCat.of R)).Modules}
    (e : tilde M ≅ F) : F.IsQuasicoherent := by
  letI := (adjunction R).isLeftAdjoint
  let T := tildeFunctor R ⋙ (E).inverse
  let P : (F.over ⊤).Presentation :=
    present T (freeTop (R := R)) M ((E).inverse.mapIso e)
  let q : F.QuasicoherentData := {
    I := PUnit.{u+1}
    X := fun _ => ⊤
    coversTop := by
      intro V x hx
      exact ⟨V, 𝟙 _, ⟨PUnit.unit, ⟨homOfLE le_top⟩⟩, hx⟩
    presentation := fun _ => P }
  constructor
  exact Nonempty.intro q

theorem iff_fractions (F : (Spec (CommRingCat.of R)).Modules) :
    F.IsQuasicoherent ↔ Fractions F :=
  ⟨fun _ => fractions F, fun h => of_iso (presentation F h)⟩

end Top

section Categories
attribute [local instance] Types.instFunLike Types.instConcreteCategory
set_option synthInstance.maxHeartbeats 300000
open GLCAffineTildeLocalQuotient GLCAffineTildeHomEquiv GLCAffineCechCategory
variable (A : Type u) [CommRing A]

/-- Full subcategory on the pin's site-level predicate, with actual
module-sheaf maps as morphisms. -/
abbrev QCoh := InducedCategory _
  (Subtype.val : {F : (Spec (CommRingCat.of A)).Modules // F.IsQuasicoherent} → _)

def underlying : QCoh A ⥤ (Spec (CommRingCat.of A)).Modules :=
  inducedFunctor (Subtype.val : {F : (Spec (CommRingCat.of A)).Modules // F.IsQuasicoherent} → _)

def associate : ModuleCat.{u} A ⥤ QCoh A where
  obj M := ⟨tilde M, of_iso (Iso.refl (tilde M))⟩
  map f := (tildeFunctor A).map f
  map_id := (tildeFunctor A).map_id
  map_comp := (tildeFunctor A).map_comp

private def fully : (associate A).FullyFaithful := by
  letI := GLCAffineCechHom.tilde_faithful A
  letI : (tildeFunctor A).Full :=
    ⟨fun {X Y} f => GLCAffineCartier.Full.tilde_full X (N := Y) f⟩
  let h := Functor.FullyFaithful.ofFullyFaithful (tildeFunctor A)
  exact { preimage := fun f => h.preimage f
          map_preimage := fun f => h.map_preimage f
          preimage_map := fun f => h.preimage_map f }

def evaluate (M : QCoh A) : tilde (Global (Subtype.val M)) ≅ Subtype.val M :=
  presentation _ ((iff_fractions _).mp (Subtype.property M))

/-- The inverse takes actual global sections. Its counit is evaluation. -/
def affine : ModuleCat.{u} A ≌ QCoh A :=
  chosen (associate A) (fully A) (fun M => Global (Subtype.val M))
    (fun M => InducedCategory.isoMk (evaluate A M))

theorem counit (M : QCoh A) :
    (underlying A).map ((affine A).counitIso.hom.app M) =
      GLCAffineReuse.evalGlobal (Subtype.val M) := rfl

theorem inverse_map {M N : QCoh A} (f : M ⟶ N) :
    (affine A).inverse.map f = globalMap ((underlying A).map f) := by
  apply (fully A).map_injective
  change (associate A).map ((fully A).preimage _) = _
  rw [(fully A).map_preimage]
  change (evaluate A M).hom ≫ (underlying A).map f ≫ (evaluate A N).inv =
    (tildeFunctor A).map (globalMap ((underlying A).map f))
  unfold evaluate
  rw [← Category.assoc, ← GLCAffineFractions.natural (Subtype.val M)
    ((iff_fractions _).mp (Subtype.property M)) ((iff_fractions _).mp (Subtype.property N))
    ((underlying A).map f), Category.assoc, Iso.hom_inv_id, Category.comp_id]

def toAffine : QCoh A ⥤ Affine A where
  obj M := ⟨Subtype.val M, (iff_fractions _).mp (Subtype.property M)⟩
  map f := f

def base : QCoh A ≌ Affine A :=
  chosen (toAffine A) { preimage := fun f => f }
    (fun M => ⟨Subtype.val M, (iff_fractions _).mpr (Subtype.property M)⟩)
    (fun M => Iso.refl M)

end Categories

section Descent
attribute [local instance] Types.instFunLike Types.instConcreteCategory
set_option synthInstance.maxHeartbeats 300000
open GLCAffineOverlapScheme GLCSchemeModulePullback
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "L" => pull (first A B)
local notation "R" => pull (second A B)

/-- An actual quasi-coherent sheaf and a geometric triangle on its
two pullbacks, with no module, presentation or coaction field. -/
structure Datum where
  sheaf : (Spec (CommRingCat.of B)).Modules
  qc : sheaf.IsQuasicoherent
  t : (L).obj sheaf ≅ (R).obj sheaf
  law : Triangle A B t

def read (M : Datum A B) : Matching A B :=
  ⟨M.sheaf, (iff_fractions _).mp M.qc, M.t, M.law⟩

/-- The induced Hom is exactly the subtype of module-sheaf maps commuting
with both geometric projections. -/
abbrev Descent := InducedCategory _ (read A B)

def write : Matching A B ⥤ Descent A B where
  obj M := ⟨M.sheaf, (iff_fractions _).mpr M.localizes, M.t, M.law⟩
  map f := f

def upstairs : Matching A B ≌ Descent A B :=
  GLCAffineCechCategory.chosen (write A B) { preimage := fun f => f }
    (read A B) (fun M => Iso.refl M)

def forgetDatum : Descent A B ⥤ (Spec (CommRingCat.of B)).Modules :=
  inducedFunctor (read A B) ⋙ coverSheaf A B

variable [Module.FaithfullyFlat A B]

/-- Ordinary effective descent along one faithfully flat affine morphism. -/
def descent : QCoh A ≌ Descent A B :=
  (base A).trans ((GLCAffineCechIntrinsic.equivalence A B).trans (upstairs A B))

/-- Natural comparison on the actual module sheaves. -/
def comparison : underlying A ⋙ pull (cover A B) ≅
    (descent A B).functor ⋙ forgetDatum A B :=
  isoWhiskerLeft (toAffine A) (GLCAffineCechIntrinsic.comparison A B)

omit [Module.FaithfullyFlat A B] in
theorem read_write (M : Matching A B) :
    read A B ((write A B).obj M) = M := rfl

end Descent

end
end GLCAffineQCoh

/-!
# Finite locally free sheaves on an affine scheme

Use isomorphisms on actual scheme pullbacks to Spec R[1/r]. Such
frames imply the site predicate of quasi-coherence. Localization of
relations and the free locus identify this condition with finite
projectivity. Restrict the ordinary affine equivalence and its natural
pullback comparison, using the project’s finite-projectivity descent
and fiber calculation. See Stacks Project, Tags 00NX and 01C5.
-/

namespace GLCAffineBundle
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace ModuleCat TensorProduct
open GLCAffineTildeFunctor GLCAffineCokernel GLCAffineQCoh GLCAffineTildeLocalQuotient
open GLCAffineOverlapScheme GLCSchemeModulePullback GLCAffinePullbackNatural
noncomputable section
universe u
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 650
set_option quotPrecheck false

section Algebra
variable {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
local notation "D" => PrimeSpectrum.basicOpen

/-- A principal cover on which the module is finite free. -/
def Charts (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ x : PrimeSpectrum R, ∃ r : R, x ∈ D r ∧
    Module.Finite (Localization.Away r) (LocalizedModule (Submonoid.powers r) M) ∧
    Module.Free (Localization.Away r) (LocalizedModule (Submonoid.powers r) M)

/-- The relations of a finite free cover become finite on the same opens.
This step uses flatness of localization, without any Noetherian assumption. -/
theorem finite_presentation (h : Charts R M) : Module.FinitePresentation R M := by
  let t := {r : R | Module.Finite (Localization.Away r) (LocalizedModule (Submonoid.powers r) M) ∧
    Module.Free (Localization.Away r) (LocalizedModule (Submonoid.powers r) M)}
  have ht : Ideal.span t = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    apply top_unique
    intro x _
    obtain ⟨r,hx,hr⟩ := h x
    exact Opens.mem_iSup.mpr ⟨r, Opens.mem_iSup.mpr ⟨hr,hx⟩⟩
  haveI : Module.Finite R M := Module.Finite.of_localizationSpan t ht (fun r => r.property.1)
  obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' R M
  apply Module.finitePresentation_of_free_of_surjective f hf
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_localizationSpan t ht
  intro r
  let S := Localization.Away r.val
  obtain ⟨hfin,hfree⟩ := r.property
  let e := LocalizedModule.equivTensorProduct (Submonoid.powers r.val) M
  haveI : Module.Finite S (S ⊗[R] M) := Module.Finite.equiv e
  haveI : Module.Free S (S ⊗[R] M) := Module.Free.of_equiv e
  haveI := Module.finitePresentation_of_projective S (S ⊗[R] M)
  apply (Module.Finite.equiv_iff (LocalizedModule.equivTensorProduct _ _)).mpr
  apply (Module.Finite.equiv_iff (LinearMap.tensorKerEquiv S S f)).mpr
  exact Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker _
    (LinearMap.lTensor_surjective S hf))

theorem charts_iff : Charts R M ↔ Module.Finite R M ∧ Module.Projective R M := by
  constructor
  · intro h
    haveI := finite_presentation M h
    refine ⟨inferInstance, Module.freeLocus_eq_univ_iff.mp ?_⟩
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨r,hx,_,hfree⟩ := h x
    exact (Module.basicOpen_subset_freeLocus_iff (M := M) (f := r)).mpr
      Module.Projective.of_free hx
  · rintro ⟨hf,hp⟩ x
    haveI := Module.finitePresentation_of_projective R M
    haveI : Module.Free (Localization.AtPrime x.asIdeal)
        (LocalizedModule x.asIdeal.primeCompl M) := Module.free_of_flat_of_isLocalRing
    obtain ⟨r,hr,hu,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      x.asIdeal.primeCompl (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M)
      (Localization.AtPrime x.asIdeal)
    exact ⟨r,hr,inferInstance,hu⟩

end Algebra

section Local
attribute [local instance] Types.instFunLike Types.instConcreteCategory
variable {R : Type u} [CommRing R]
local notation "X" => Spec (CommRingCat.of R)

/-- A frame is an actual isomorphism with a finite coproduct of copies
of the structure sheaf, allowing the empty basis. -/
def Framed (F : (Spec (CommRingCat.of R)).Modules) : Prop :=
  ∃ I : Type u, Finite I ∧
    Nonempty (F ≅ SheafOfModules.free (R := (X).ringCatSheaf) I)

/-- Triviality is local on the standard open basis. No frames or
common rank are chosen as part of an object. -/
def LocallyFree (F : (Spec (CommRingCat.of R)).Modules) : Prop :=
  ∀ p : PrimeSpectrum R, ∃ r : R, p ∈ PrimeSpectrum.basicOpen r ∧
    Framed ((pull (GLCAffineSlice.chart r)).obj F)

theorem local_congr {F G : (Spec (CommRingCat.of R)).Modules} (e : F ≅ G)
    (h : LocallyFree F) : LocallyFree G := by
  intro p
  obtain ⟨r,hr,I,hI,⟨b⟩⟩ := h p
  exact ⟨r,hr,I,hI,⟨((pull (GLCAffineSlice.chart r)).mapIso e).symm ≪≫ b⟩⟩

def freeCoordinates (R : Type u) [CommRing R] (I : Type u) [Fintype I] :
    freeModule R I ≅ ModuleCat.of R (I → R) := by
  classical
  exact ModuleCat.coprodIsoDirectSum (fun _ : I => ModuleCat.of R R) ≪≫
    (DirectSum.linearEquivFunOnFintype R I (fun _ => R)).toModuleIso

private def reflectIso {M N : ModuleCat.{u} R} (e : tilde M ≅ tilde N) : M ≅ N :=
  (GLCAffineQCoh.affine R).fullyFaithfulFunctor.preimageIso (InducedCategory.isoMk e)

theorem framed_iff (M : ModuleCat.{u} R) {F : (Spec (CommRingCat.of R)).Modules}
    (e : tilde M ≅ F) : Framed F ↔ Module.Finite R M ∧ Module.Free R M := by
  constructor
  · rintro ⟨I,hI,⟨b⟩⟩
    letI := Fintype.ofFinite I
    let a : M ≅ ModuleCat.of R (I → R) :=
      reflectIso (e ≪≫ b ≪≫ (freeIso I).symm) ≪≫ freeCoordinates R I
    let d : (I → R) ≃ₗ[R] M := a.symm.toLinearEquiv
    exact ⟨Module.Finite.equiv d, Module.Free.of_equiv d⟩
  · rintro ⟨hf,hb⟩
    let I := Module.Free.ChooseBasisIndex R M
    let c : M ≅ ModuleCat.of R (I → R) := (Module.Free.chooseBasis R M).equivFun.toModuleIso
    exact ⟨I,inferInstance,⟨e.symm ≪≫
      (tildeFunctor R).mapIso (c ≪≫ (freeCoordinates R I).symm) ≪≫ freeIso I⟩⟩

def restrictIso (M : ModuleCat.{u} R) (r : R) :
    tilde (ModuleCat.of (Localization.Away r) (LocalizedModule (Submonoid.powers r) M)) ≅
      (pull (GLCAffineSlice.chart r)).obj (tilde M) :=
  (tildeFunctor (Localization.Away r)).mapIso
      (LocalizedModule.equivTensorProduct (Submonoid.powers r) M).toModuleIso ≪≫
    ((pullToTensorNatIso (R := R) (S := Localization.Away r)).app M).symm

theorem local_iff (M : ModuleCat.{u} R) {F : (Spec (CommRingCat.of R)).Modules}
    (e : tilde M ≅ F) : LocallyFree F ↔ Module.Finite R M ∧ Module.Projective R M := by
  rw [← charts_iff M]
  exact forall_congr' fun p => exists_congr fun r => and_congr_right fun _ =>
    framed_iff _ (restrictIso M r ≪≫ (pull (GLCAffineSlice.chart r)).mapIso e)

end Local

section Recognition
open GLCAffineSlice
attribute [local instance] Types.instFunLike Types.instConcreteCategory

/-- The image-open calculation on the top slice agrees with actual
scheme pullback because the two functors have the same right adjoint. -/
def imagePull {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    (topEquiv Y).inverse ⋙ restrict j le_top ≅ pull j := by
  let a := (topEquiv Y).symm.toAdjunction.comp (imageAdjunction j le_top)
  let e : direct j ⊤ ⋙ (topEquiv Y).functor ≅ push j :=
    isoWhiskerLeft (push j) (topEquiv Y).counitIso
  exact (a.ofNatIsoRight e).leftAdjointUniq
    (SheafOfModules.pullbackPushforwardAdjunction (ringMap j))

def onImage {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (F : Y.Modules) :
    (restrict j le_rfl).obj (F.over j.opensRange) ≅ (pull j).obj F :=
  (imagePull j).app F

variable {R : Type u} [CommRing R]

/-- A frame on the affine open gives a presentation on the corresponding
site slice, with no quasi-coherence assumption on the ambient sheaf. -/
def chartPresentation {Y : Scheme.{u}} (j : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion j]
    (F : Y.Modules) (I : Type u)
    (e : (pull j).obj F ≅ SheafOfModules.free (R := (Spec (CommRingCat.of R)).ringCatSheaf) I) :
    (F.over j.opensRange).Presentation := by
  let E := sliceEquivalence j le_rfl le_rfl
  let T := tildeFunctor R ⋙ E.inverse
  letI := (adjunction R).isLeftAdjoint
  let b (J : Type u) : T.obj (freeModule R J) ≅
      SheafOfModules.free (R := Y.ringCatSheaf.over j.opensRange) J :=
    E.inverse.mapIso (freeIso J ≪≫ freeTransport j le_rfl J) ≪≫ (E.unitIso.app _).symm
  exact present T b (freeModule R I)
    (E.inverse.mapIso (freeIso I ≪≫ e.symm ≪≫ (onImage j F).symm) ≪≫ (E.unitIso.app _).symm)

theorem qc_of_local {F : (Spec (CommRingCat.of R)).Modules} (h : LocallyFree F) :
    F.IsQuasicoherent := by
  choose r hr I _ e using h
  let q : F.QuasicoherentData := {
    I := PrimeSpectrum R
    X := fun p => (chart (r p)).opensRange
    coversTop := by
      intro V p hp
      let W := (chart (r p)).opensRange
      have m : p ∈ W := by rw [show W = _ from chart_range _]; exact hr p
      exact ⟨V ⊓ W, homOfLE inf_le_left, ⟨p, ⟨homOfLE inf_le_right⟩⟩, hp,m⟩
    presentation := fun p => chartPresentation (chart (r p)) F (I p) (e p).some }
  constructor
  exact Nonempty.intro q

end Recognition

/-- Restrict an equivalence to two full subcategories when the forward
object condition is both preserved and reflected. -/
def cut {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : ∀ X, P X ↔ Q (e.functor.obj X))
    (stable : ∀ {X Y}, (X ≅ Y) → Q X → Q Y) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := Q.lift (P.ι ⋙ e.functor) (fun X => (h X.obj).mp X.property)
  inverse := P.lift (Q.ι ⋙ e.inverse)
    (fun X => (h _).mpr (stable (e.counitIso.app X.obj).symm X.property))
  unitIso := NatIso.ofComponents (fun X => P.isoMk (e.unitIso.app X.obj))
    (fun f => e.unitIso.hom.naturality (P.ι.map f))
  counitIso := NatIso.ofComponents (fun X => Q.isoMk (e.counitIso.app X.obj))
    (fun f => e.counitIso.hom.naturality (Q.ι.map f))
  functor_unitIso_comp X := e.functor_unitIso_comp X.obj

section Bundles
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

def projective : ObjectProperty (ModuleCat.{u} A) :=
  fun M => Module.Finite A M ∧ Module.Projective A M

def bundle : ObjectProperty (QCoh A) :=
  fun F => LocallyFree ((underlying A).obj F)

def matching : ObjectProperty (GLCAffineQCoh.Descent A B) :=
  fun D => LocallyFree ((forgetDatum A B).obj D)

def affineBundles : (projective A).FullSubcategory ≌ (bundle A).FullSubcategory :=
  cut (affine A) _ _ (fun M => (local_iff M (Iso.refl _)).symm)
    (fun e => local_congr ((underlying A).mapIso e))

/-- Detection on actual pullbacks, via evaluation followed by the
affine pullback comparison and faithfully flat finite projectivity. -/
theorem pull_iff [Module.FaithfullyFlat A B] (M : QCoh A) :
    LocallyFree ((pull (cover A B)).obj ((underlying A).obj M)) ↔ bundle A M := by
  let N := Global (Subtype.val M)
  let c : tilde ((tensorFunctor A B).obj N) ≅
      (pull (cover A B)).obj ((underlying A).obj M) :=
    ((pullToTensorNatIso (R := A) (S := B)).app N).symm ≪≫
      (pull (cover A B)).mapIso (evaluate A M)
  exact (local_iff _ c).trans ((GLCFiniteDescent.finite_projective_baseChange_iff A B N).trans
    (local_iff N (evaluate A M)).symm)

variable [Module.FaithfullyFlat A B]

theorem matching_iff (M : QCoh A) :
    bundle A M ↔ matching A B ((descent A B).functor.obj M) :=
  (pull_iff A B M).symm.trans
    ⟨local_congr ((GLCAffineQCoh.comparison A B).app M), local_congr ((GLCAffineQCoh.comparison A B).app M).symm⟩

/-- All compatible sheaf morphisms are retained and both round trips
are inherited from the ordinary QCoh descent equivalence. -/
def descentBundles :
    (bundle A).FullSubcategory ≌ (matching A B).FullSubcategory :=
  cut (descent A B) _ _ (matching_iff A B)
    (fun e => local_congr ((forgetDatum A B).mapIso e))

def bundlePullback :
    (bundle A).ι ⋙ underlying A ⋙ pull (cover A B) ≅
      (descentBundles A B).functor ⋙ (matching A B).ι ⋙ forgetDatum A B :=
  isoWhiskerLeft (bundle A).ι (GLCAffineQCoh.comparison A B)

end Bundles

section Rank
open GLCFiniteDescent GLCAffineFractions
attribute [local instance] Types.instFunLike Types.instConcreteCategory
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Arbitrary module sheaves with these local frames can enter the
equivalence directly. The site predicate follows from the frames. -/
def ofLocal (F : (Spec (CommRingCat.of A)).Modules) (h : LocallyFree F) :
    (bundle A).FullSubcategory := ⟨⟨F, qc_of_local h⟩,h⟩

/-- An upstairs bundle needs only its actual transition and cocycle.
As downstairs, the local frame condition supplies the site predicate. -/
def ofMatching (F : (Spec (CommRingCat.of B)).Modules) (h : LocallyFree F)
    (t : (pull (first A B)).obj F ≅ (pull (second A B)).obj F)
    (law : GLCAffineCechIntrinsic.Triangle A B t) :
    (matching A B).FullSubcategory :=
  ⟨⟨F, qc_of_local h, t, law⟩, h⟩

/-- Rank measured by the localizations of actual global sections. -/
def rank (F : (Spec (CommRingCat.of A)).Modules) (p : PrimeSpectrum A) : ℕ :=
  Module.rankAtStalk (Global F) p

theorem rank_pull {F : (Spec (CommRingCat.of A)).Modules}
    {G : (Spec (CommRingCat.of B)).Modules} (e : (pull (cover A B)).obj F ≅ G)
    (h : LocallyFree F) (q : PrimeSpectrum B) :
    rank A F ((algebraMap A B).specComap q) = rank B G q := by
  let v := presentation F ((iff_fractions F).mp (qc_of_local h))
  let c : tilde ((tensorFunctor A B).obj (Global F)) ≅ G :=
    ((pullToTensorNatIso (R := A) (S := B)).app (Global F)).symm ≪≫
      (pull (cover A B)).mapIso v ≪≫ e
  let d := c ≪≫ (presentation G (of_presentation G c)).symm
  let k : (tensorFunctor A B).obj (Global F) ≅ Global G :=
    (affine B).fullyFaithfulFunctor.preimageIso (InducedCategory.isoMk d)
  let l : (B ⊗[A] Global F) ≃ₗ[B] Global G := k.toLinearEquiv
  obtain ⟨hf,hp⟩ := (local_iff _ v).mp h
  haveI := Module.Finite.equiv l
  haveI := Module.Projective.of_equiv l
  unfold rank
  rw [rankAtStalk_eq_fiber, rankAtStalk_eq_fiber]
  exact fiber_finrank_eq A B l q

variable [Module.FaithfullyFlat A B]

theorem rank_forward (M : (bundle A).FullSubcategory) (q : PrimeSpectrum B) :
    rank A ((underlying A).obj M.obj) ((algebraMap A B).specComap q) =
      rank B ((forgetDatum A B).obj ((descentBundles A B).functor.obj M).obj) q :=
  rank_pull A B ((bundlePullback A B).app M) M.property q

theorem constant_rank (M : (bundle A).FullSubcategory) (n : ℕ) :
    (∀ p, rank A ((underlying A).obj M.obj) p = n) ↔
    ∀ q, rank B ((forgetDatum A B).obj ((descentBundles A B).functor.obj M).obj) q = n := by
  constructor
  · intro h q
    exact (rank_forward A B M q).symm.trans (h _)
  · intro h p
    obtain ⟨q,rfl⟩ := PrimeSpectrum.specComap_surjective_of_faithfullyFlat (B := B) p
    exact (rank_forward A B M q).trans (h q)

end Rank

section Fixed
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

theorem rank_congr {M N : ModuleCat.{u} A} (e : M ≅ N) (p : PrimeSpectrum A) :
    Module.rankAtStalk M p = Module.rankAtStalk N p :=
  ((LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).trans
    ((AlgebraTensorModule.congr
      (LinearEquiv.refl (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))
      e.toLinearEquiv).trans
      (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl N).symm)).finrank_eq

variable (n : ℕ)

def moduleRank : ObjectProperty (projective A).FullSubcategory := fun M =>
  ∀ p : PrimeSpectrum A, Module.rankAtStalk M.obj p = n

def baseRank : ObjectProperty (bundle A).FullSubcategory := fun M =>
  ∀ p, rank A ((underlying A).obj M.obj) p = n

def coverRank : ObjectProperty (matching A B).FullSubcategory := fun D =>
  ∀ q, rank B ((forgetDatum A B).obj D.obj) q = n

/-- The affine correspondence at fixed rank, using its actual unit. -/
def affineRank : (moduleRank A n).FullSubcategory ≌ (baseRank A n).FullSubcategory :=
  cut (affineBundles A) _ _ (fun M => forall_congr' fun p =>
    Eq.congr_left (rank_congr A ((affine A).unitIso.app M.obj) p))
    (fun e h p => (rank_congr A
      ((globalSections A).mapIso ((underlying A).mapIso ((bundle A).ι.mapIso e))) p).symm.trans (h p))

/-- The same geometric descent equivalence at every fixed rank,
including rank one. Morphisms need not be invertible. -/
def descentRank [Module.FaithfullyFlat A B] :
    (baseRank A n).FullSubcategory ≌ (coverRank A B n).FullSubcategory :=
  cut (descentBundles A B) _ _ (fun M => constant_rank A B M n)
    (fun e h q => (rank_congr B
      ((globalSections B).mapIso ((forgetDatum A B).mapIso ((matching A B).ι.mapIso e))) q).symm.trans (h q))

end Fixed

end
end GLCAffineBundle

/-! Free rank-one frames on the chosen affine cover. Arrows may change the frame.
The overlap is oriented from the first projection to the second. -/

namespace GLCAffineLine
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineOverlapScheme GLCSchemeModulePullback GLCAffineTildeFunctor
open GLCRankOneUnitCocycle GLCRankOneFrameChange GLCRankOneGauge

noncomputable section
universe u
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 600
set_option quotPrecheck false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "Ln" => ModuleCat.of B B
local notation "L" => pull (first A B)
local notation "R" => pull (second A B)

/-- In a fixed frame the entire geometric triangle is exactly a normalized unit cocycle. -/
def coordinates : Cocycle A B ≃
    {t : GLCAffineCechObject.Transition A B Ln // GLCAffineCechObject.Cocycle A B Ln t} :=
  (cocycleEquivDatum A B).trans (GLCAffineCechObject.datumEquiv A B Ln)

private def mult (w : B) : Ln ⟶ Ln :=
  ModuleCat.ofHom (LinearMap.mulRight B w)

private theorem mult_comp (w v : B) : mult B w ≫ mult B v = mult B (w * v) :=
  ModuleCat.hom_ext (LinearMap.ext fun b => mul_assoc b w v)

private theorem mult_one : mult B 1 = 𝟙 Ln :=
  ModuleCat.hom_ext (LinearMap.ext fun b => mul_one b)

private def unitIso (w : Bˣ) : Ln ≅ Ln where
  hom := mult B w
  inv := mult B (↑w⁻¹ : B)
  hom_inv_id := by rw [mult_comp, Units.mul_inv, mult_one]
  inv_hom_id := by rw [mult_comp, Units.inv_mul, mult_one]

private theorem mult_ext (f : Ln ⟶ Ln) : mult B (f.hom (1 : B)) = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  simpa only [smul_eq_mul, mul_one] using (f.hom.map_smul b (1 : B)).symm

private theorem mult_inj : Function.Injective (mult B) := by
  intro a b h
  have e : (1 : B) * a = 1 * b := congrArg (fun f : Ln ⟶ Ln => f.hom (1 : B)) h
  simpa only [one_mul] using e

/-- A change of frame is an actual automorphism of the associated free sheaf. -/
def scale : Bˣ ≃ (tilde Ln ≅ tilde Ln) := by
  letI := GLCAffineCechHom.tilde_faithful B
  letI : (tildeFunctor B).Full :=
    ⟨fun {X Y} f => GLCAffineCartier.Full.tilde_full X (N := Y) f⟩
  refine Equiv.trans (Equiv.ofBijective (unitIso B) ⟨?_, ?_⟩)
    ((Functor.FullyFaithful.ofFullyFaithful (tildeFunctor B)).isoEquiv (X := Ln) (Y := Ln))
  · intro a b h
    exact Units.ext (mult_inj B (congrArg Iso.hom h))
  · intro i
    have h : i.hom.hom (1 : B) * i.inv.hom (1 : B) = (1 : B) := by
      apply mult_inj B
      rw [← mult_comp, mult_ext, mult_ext, i.hom_inv_id, mult_one]
    exact ⟨⟨_, _, h, (mul_comm ..).trans h⟩, Iso.ext (mult_ext B i.hom)⟩

private theorem tensor_mult (w : B) (x : B ⊗[A] B) :
    AlgebraTensorModule.lTensor B B ((mult B w).hom.restrictScalars A) x =
      ((1 : B) ⊗ₜ[A] w) * x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero]
  | add x y hx hy => rw [map_add, hx, hy, mul_add]
  | tmul b c =>
    rw [AlgebraTensorModule.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_comm w c]
    rfl

/-- Test the two pullbacks of a unit on the geometric overlap, including factor order. -/
theorem square_iff (U V : Cocycle A B) (w : Bˣ) :
    (L).map (scale B w).hom ≫ (coordinates A B V).val.hom =
      (coordinates A B U).val.hom ≫ (R).map (scale B w).hom ↔ reframe A B U w = V := by
  refine (GLCAffineCechHom.matches_iff A B (P := Ln) (Q := Ln) (datum A B U)
    (datum A B V) (mult B w)).trans ?_
  constructor
  · intro h
    have e := h (1 : B)
    change (datum A B V).rho (1 * (w : B)) = _ at e
    rw [one_mul, tensor_mult, datum_rho_one, datum_rho] at e
    exact GLCRankOneIso.reframe_eq_of_compatible A B U V w e
  · rintro rfl b
    change (datum A B _).rho (b * (w : B)) = _
    rw [tensor_mult, datum_rho, datum_rho, show ((b * (w : B)) ⊗ₜ[A] (1 : B)) =
      (b ⊗ₜ[A] (1 : B)) * ((w : B) ⊗ₜ[A] (1 : B)) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one], mul_assoc]
    rw [show ((w : B) ⊗ₜ[A] (1 : B)) * _ = _ from reframe_compatible A B U w]
    ac_rfl

/-- The action groupoid for changes of frame by units on Spec B. -/
structure Gauge where
  u : Cocycle A B

instance gaugeGroupoid : Groupoid (Gauge A B) where
  Hom X Y := {w : Bˣ // reframe A B X.u w = Y.u}
  id X := ⟨1, reframe_one A B X.u⟩
  comp f g := ⟨f.val * g.val, by rw [reframe_mul, f.property, g.property]⟩
  id_comp f := Subtype.ext (one_mul f.val)
  comp_id f := Subtype.ext (mul_one f.val)
  assoc f g h := Subtype.ext (mul_assoc f.val g.val h.val)
  inv f := ⟨f.val⁻¹, (congrArg (fun U => reframe A B U f.val⁻¹)
    f.property.symm).trans (reframe_inverse A B _ _)⟩
  inv_comp f := Subtype.ext (inv_mul_cancel f.val)
  comp_inv f := Subtype.ext (mul_inv_cancel f.val)

/-- A line with a chosen frame on this cover and an actual geometric descent datum.
Isomorphisms respect descent but need not preserve the frame. -/
structure Framed where
  sheaf : (Spec (CommRingCat.of B)).Modules
  frame : tilde Ln ≅ sheaf
  t : (L).obj sheaf ≅ (R).obj sheaf
  law : GLCAffineCechIntrinsic.Triangle A B t

instance framedGroupoid : Groupoid (Framed A B) where
  Hom X Y := {e : X.sheaf ≅ Y.sheaf // (L).map e.hom ≫ Y.t.hom = X.t.hom ≫ (R).map e.hom}
  id X := ⟨Iso.refl _, by simp⟩
  comp f g := ⟨f.val ≪≫ g.val, by
    rw [Iso.trans_hom, Functor.map_comp, Functor.map_comp, Category.assoc, g.property,
      ← Category.assoc, f.property, Category.assoc]⟩
  id_comp f := Subtype.ext (Iso.ext (Category.id_comp f.val.hom))
  comp_id f := Subtype.ext (Iso.ext (Category.comp_id f.val.hom))
  assoc f g h := Subtype.ext (Iso.ext (Category.assoc f.val.hom g.val.hom h.val.hom))
  inv f := ⟨f.val.symm, by
    apply (cancel_epi ((L).mapIso f.val).hom).mp
    simp only [Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc, f.property,
      ← Functor.map_comp, Iso.hom_inv_id, (L).map_id, Category.id_comp]
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, (R).map_id, Category.comp_id]⟩
  inv_comp f := Subtype.ext (Iso.ext f.val.inv_hom_id)
  comp_inv f := Subtype.ext (Iso.ext f.val.hom_inv_id)

/-- The unit action is realized by multiplication in the given cover frame. -/
def realize : Gauge A B ⥤ Framed A B where
  obj X := ⟨tilde Ln, Iso.refl _, (coordinates A B X.u).val, (coordinates A B X.u).property⟩
  map {X Y} f := ⟨scale B f.val, (square_iff A B X.u Y.u f.val).mpr f.property⟩
  map_id _ := by
    apply Subtype.ext
    apply Iso.ext
    change (tildeFunctor B).map (mult B 1) = 𝟙 _
    rw [mult_one, (tildeFunctor B).map_id]
  map_comp f g := by
    apply Subtype.ext
    apply Iso.ext
    exact (congrArg (tildeFunctor B).map (mult_comp B f.val g.val).symm).trans
      ((tildeFunctor B).map_comp _ _)

def fullyFaithful : (realize A B).FullyFaithful where
  preimage {X Y} f := ⟨(scale B).symm f.val, by
    apply (square_iff A B X.u Y.u _).mp
    rw [Equiv.apply_symm_apply]
    exact f.property⟩
  map_preimage f := Subtype.ext ((scale B).apply_symm_apply f.val)
  preimage_map f := Subtype.ext ((scale B).symm_apply_apply f.val)

/-- Read the unit after pulling the supplied triangle into its specified frame. -/
def read (X : Framed A B) : Gauge A B :=
  ⟨(coordinates A B).symm ⟨_, GLCAffineCechIntrinsic.triangle_change A B X.frame X.t X.law⟩⟩

theorem read_transition (X : Framed A B) :
    (coordinates A B (read A B X).u).val =
      (L).mapIso X.frame ≪≫ X.t ≪≫ ((R).mapIso X.frame).symm :=
  congrArg Subtype.val ((coordinates A B).apply_symm_apply _)

def frameArrow (X : Framed A B) : (realize A B).obj (read A B X) ⟶ X :=
  ⟨X.frame, by
    change (L).map X.frame.hom ≫ X.t.hom =
      (coordinates A B (read A B X).u).val.hom ≫ (R).map X.frame.hom
    rw [read_transition]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← Functor.mapIso_hom, Iso.inv_hom_id, Category.comp_id]⟩

/-- Classification on the fixed cover, before taking isomorphism classes. -/
def equivalence : Gauge A B ≌ Framed A B :=
  GLCAffineCechCategory.chosen (realize A B) (fullyFaithful A B) (read A B)
    (fun X => asIso (frameArrow A B X))

section Effective
open GLCAffineBundle (bundle matching ofMatching descentBundles)
open GLCAffineQCoh (underlying forgetDatum)
attribute [local instance] Types.instFunLike Types.instConcreteCategory
set_option synthInstance.maxHeartbeats 300000

/-- A downstairs vector bundle trivializable as a line on this specific cover. -/
def splitOn : ObjectProperty (bundle A).FullSubcategory := fun X =>
  Nonempty (tilde Ln ≅ (pull (cover A B)).obj ((underlying A).obj X.obj))

def admitsFrame : ObjectProperty (matching A B).FullSubcategory := fun X =>
  Nonempty (tilde Ln ≅ (forgetDatum A B).obj X.obj)

local notation "Up" => (admitsFrame A B).FullSubcategory
local notation "Down" => (splitOn A B).FullSubcategory

private def forgetFrame : Framed A B ⥤ Up where
  obj X := ⟨ofMatching A B X.sheaf
    ((GLCAffineBundle.local_iff Ln X.frame).mpr ⟨inferInstance, inferInstance⟩)
    X.t X.law, ⟨X.frame⟩⟩
  map f := ⟨f.val.hom, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def upstairsSheaf := (admitsFrame A B).ι ⋙ (matching A B).ι ⋙ forgetDatum A B

private def forgetFull : (Core.functorToCore (forgetFrame A B)).FullyFaithful where
  preimage f := ⟨(upstairsSheaf A B).mapIso f, f.hom.property⟩
  map_preimage _ := Iso.ext rfl
  preimage_map _ := Subtype.ext (Iso.ext rfl)

private def addFrame (X : Up) : Framed A B :=
  ⟨_, Classical.choice X.property, (GLCAffineQCoh.Datum.t X.obj.obj),
    (GLCAffineQCoh.Datum.law X.obj.obj)⟩

/-- Forgetting the choice of trivialization retains every descent isomorphism. -/
def forgetEquivalence : Framed A B ≌ Core Up :=
  GLCAffineCechCategory.chosen (Core.functorToCore (forgetFrame A B))
    (forgetFull A B) (addFrame A B) (fun X => Iso.refl X)

variable [Module.FaithfullyFlat A B]

private def restricted : Down ≌ Up :=
  GLCAffineBundle.cut (descentBundles A B) _ _
    (fun X => ⟨fun ⟨e⟩ => ⟨e ≪≫ (GLCAffineBundle.bundlePullback A B).app X⟩,
      fun ⟨e⟩ => ⟨e ≪≫ ((GLCAffineBundle.bundlePullback A B).app X).symm⟩⟩)
    (fun e ⟨i⟩ => ⟨i ≪≫ ((matching A B).ι ⋙ forgetDatum A B).mapIso e⟩)

/-- All isomorphisms of actual bundles split as a free line by Spec B → Spec A. -/
def lines : Gauge A B ≌ Core Down :=
  (equivalence A B).trans ((forgetEquivalence A B).trans (restricted A B).symm.core)

end Effective

/-- Tensoring two arrows multiplies their units, in the same orientation. -/
theorem product_reframe (U V : Cocycle A B) (w v : Bˣ) :
    GLCRankOneTensor.product A B (reframe A B U w) (reframe A B V v) =
      reframe A B (GLCRankOneTensor.product A B U V) (w * v) := by
  have ext : ∀ S T : Cocycle A B, S.coeff = T.coeff → S = T := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl
    rfl
  apply ext
  change coboundary A B w * U.coeff * (coboundary A B v * V.coeff) =
    coboundary A B (w * v) * (U.coeff * V.coeff)
  rw [coboundary_mul, mul_mul_mul_comm]

section Tensor
open GLCAffineFractions GLCAffineTildeLocalQuotient GLCAffineTildeHomEquiv
open GLCAmitsurCoaction (invariants)
open GLCRankOneTensor (product tensorIso)
variable [Module.FaithfullyFlat A B]
local notation "I[" U "]" => invariants A B B (datum A B U)

/-- Underlying sheaf of the descended line supplied by the groupoid equivalence. -/
def glued (U : Cocycle A B) : (Spec (CommRingCat.of A)).Modules :=
  (GLCAffineQCoh.underlying A).obj
    ((Core.inclusion _).obj ((lines A B).functor.obj ⟨U⟩)).obj.obj

/-- Compare the canonical global-sections presentation used in bundle descent
with the fixed free frame used in the equalizer calculation. -/
def invariantIso (U : Cocycle A B) : tilde (ModuleCat.of A I[U]) ≅ glued A B U := by
  let X : GLCAffineCechCategory.Descent A B :=
    ⟨Ln, (coordinates A B U).val, (coordinates A B U).property⟩
  let T := (GLCAffineCechCategory.equivalence A B).inverse ⋙
    inducedFunctor (tildeFunctor A).obj
  have h : GLCAffineCechObject.recover A B Ln X.t X.law = datum A B U :=
    GLCAffineCechObject.recover_transition A B Ln (datum A B U)
  have e : tilde (ModuleCat.of A I[U]) = T.obj X := by
    change tilde (GLCAffineCechRecovery.invariantModule A B Ln (datum A B U)) =
      tilde (GLCAffineCechRecovery.invariantModule A B Ln
        (GLCAffineCechObject.recover A B Ln X.t X.law))
    rw [h]
  exact eqToIso e ≪≫ T.mapIso ((GLCAffineCechIntrinsic.coverEquiv A B).unitIso.app X)

/-- In the affine module tensor model, the product coefficient glues the
tensor product. The source uses the invariant presentations of both lines. -/
def tensorGlue (U V : Cocycle A B) :
    tilde (ModuleCat.of A (I[U] ⊗[A] I[V])) ≅ glued A B (product A B U V) :=
  (tildeFunctor A).mapIso (tensorIso A B U V).toModuleIso ≪≫
    invariantIso A B (product A B U V)

/-- Global sections of the actual descended object in invariant coordinates. -/
def sections (U : Cocycle A B) : Global (glued A B U) ≃ₗ[A] I[U] := by
  let e := presentation (glued A B U) (of_presentation _ (invariantIso A B U))
  let i : Global (glued A B U) ≅ ModuleCat.of A I[U] :=
    (GLCAffineQCoh.affine A).fullyFaithfulFunctor.preimageIso
      (InducedCategory.isoMk (e ≪≫ (invariantIso A B U).symm))
  exact i.toLinearEquiv

/-- Multiplication identifies the tensor of the two actual modules of
global sections with the sections of the line glued by the product. -/
def tensorSections (U V : Cocycle A B) :
    Global (glued A B U) ⊗[A] Global (glued A B V) ≃ₗ[A] Global (glued A B (product A B U V)) :=
  (TensorProduct.congr (sections A B U) (sections A B V)).trans
    ((tensorIso A B U V).trans (sections A B (product A B U V)).symm)

theorem tensorSections_apply (U V : Cocycle A B) (m : Global (glued A B U))
    (n : Global (glued A B V)) :
    (sections A B _ (tensorSections A B U V (m ⊗ₜ[A] n))).val =
      (sections A B U m).val * (sections A B V n).val := by
  rw [tensorSections, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, GLCRankOneTensor.tensorIso_tmul]
  rfl

end Tensor

end
end GLCAffineLine

/-! Symmetric tensor comparison on global sections of the descended lines.
The splitting cover is fixed throughout. -/

namespace GLCAffinePicard
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineLine GLCAffineTildeFunctor GLCAffineTildeLocalQuotient
open GLCRankOneUnitCocycle GLCRankOneTensor
open GLCAffineCechRecovery GLCAmitsurRoundTrip

noncomputable section
universe u
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 800
set_option quotPrecheck false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "Ln" => ModuleCat.of B B
local notation "I[" U "]" => GLCAmitsurCoaction.invariants A B B (datum A B U)

section Presentations
open GLCAffineTildeHomEquiv (globalMap)

private def readIso {M : ModuleCat.{u} A} {X : (Spec (CommRingCat.of A)).Modules}
    (u : tilde M ≅ X) : Global X ≅ M :=
  (GLCAffineQCoh.affine A).fullyFaithfulFunctor.preimageIso
    (InducedCategory.isoMk
      (GLCAffineFractions.presentation _ (GLCAffineFractions.of_presentation _ u) ≪≫ u.symm))

private theorem read_hom {M : ModuleCat.{u} A} {X : (Spec (CommRingCat.of A)).Modules}
    (u : tilde M ≅ X) :
    (tildeFunctor A).map (readIso A u).hom ≫ u.hom = GLCAffineReuse.evalGlobal X := by
  have h := (GLCAffineQCoh.affine A).fullyFaithfulFunctor.map_preimage
    (X := Global X) (Y := M)
    (InducedCategory.isoMk (GLCAffineFractions.presentation _
      (GLCAffineFractions.of_presentation _ u) ≪≫ u.symm)).hom
  change (tildeFunctor A).map (readIso A u).hom = GLCAffineReuse.evalGlobal X ≫ u.inv at h
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem through {M N : ModuleCat.{u} A} {X Y : (Spec (CommRingCat.of A)).Modules}
    (u : tilde M ≅ X) (v : tilde N ≅ Y) (b : M ⟶ N) (f : X ⟶ Y)
    (h : u.hom ≫ f = (tildeFunctor A).map b ≫ v.hom) (m : Global X) :
    (readIso A v).toLinearEquiv (globalMap f m) = b.hom ((readIso A u).toLinearEquiv m) := by
  letI := GLCAffineCechHom.tilde_faithful A
  have k : globalMap f ≫ (readIso A v).hom = (readIso A u).hom ≫ b := by
    apply (tildeFunctor A).map_injective
    apply (cancel_mono v.hom).mp
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, read_hom, Category.assoc,
      ← h, ← Category.assoc, read_hom]
    exact GLCAffineReuse.evalGlobal_naturality f
  exact ConcreteCategory.congr_hom k m
end Presentations

section Maps
open GLCAffineTildeHomEquiv (globalMap)
variable [Module.FaithfullyFlat A B]

omit [Module.FaithfullyFlat A B] in
private theorem compatible {U V : Gauge A B} (f : U ⟶ V) :
    GLCRankOneFrameChange.Compatible A B U.u V.u (f.val : B) :=
  (congrArg (fun W => GLCRankOneFrameChange.Compatible A B U.u W (f.val : B))
    f.property).mp (GLCRankOneGauge.reframe_compatible A B U.u f.val)

private def invMap {U V : Gauge A B} (f : U ⟶ V) :
    ModuleCat.of A I[U.u] ⟶ ModuleCat.of A I[V.u] :=
  ModuleCat.ofHom (GLCRankOneFrameChange.invariantMap A B U.u V.u f.val (compatible A B f))

/-- The actual sheaf morphism in the invariant presentations of the descended objects. -/
def sheafMap {U V : Gauge A B} (f : U ⟶ V) : glued A B U.u ⟶ glued A B V.u :=
  (invariantIso A B U.u).inv ≫ (tildeFunctor A).map (invMap A B f) ≫ (invariantIso A B V.u).hom

private theorem invariant_natural {U V : Gauge A B} (f : U ⟶ V) :
    (invariantIso A B U.u).hom ≫ sheafMap A B f =
      (tildeFunctor A).map (invMap A B f) ≫ (invariantIso A B V.u).hom :=
  Iso.hom_inv_id_assoc _ _

private theorem scalar_map {U V : Gauge A B} (f : U ⟶ V) (m : Global (glued A B U.u)) :
    (sections A B V.u (globalMap (sheafMap A B f) m)).val =
      (sections A B U.u m).val * (f.val : B) := by
  exact congrArg Subtype.val
    (through A (invariantIso A B U.u) (invariantIso A B V.u) (invMap A B f) (sheafMap A B f)
      (invariant_natural A B f) m)

/-- Check the functor laws in injective coordinates, keeping the sheaf presentations opaque. -/
private def via (M : Gauge A B → ModuleCat.{u} A)
    (s : ∀ X : Gauge A B, M X ≃ₗ[A] GLCAmitsurCoaction.invariants A B B (datum A B X.u))
    (g : ∀ {X Y : Gauge A B}, (X ⟶ Y) → (M X ⟶ M Y))
    (hg : ∀ {X Y : Gauge A B} (f : X ⟶ Y) (m : M X),
      (s Y (g f m)).val = (s X m).val * (f.val : B)) : Gauge A B ⥤ ModuleCat.{u} A where
  obj := M
  map := g
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    apply (s X).injective
    apply Subtype.ext
    exact (hg (𝟙 X) m).trans (mul_one _)
  map_comp {X Y Z} f k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    apply (s Z).injective
    apply Subtype.ext
    change (s Z (g (f ≫ k) m)).val = (s Z (g k (g f m))).val
    rw [hg, hg, hg, mul_assoc]
    rfl

/-- Take actual global sections on objects and on the descended gauge maps. -/
def gamma : Gauge A B ⥤ ModuleCat.{u} A :=
  via A B (fun U => Global (glued A B U.u)) (fun U => sections A B U.u)
    (fun f => globalMap (sheafMap A B f)) (scalar_map A B)

theorem sections_map {U V : Gauge A B} (f : U ⟶ V) (m : (gamma A B).obj U) :
    (sections A B V.u ((gamma A B).map f m)).val =
      (sections A B U.u m).val * (f.val : B) :=
  scalar_map A B f m

/-- A gauge descends to this sheaf map. In the invariant presentations
its pullback is multiplication by the original unit in the cover frame. -/
theorem pullback {U V : Gauge A B} (f : U ⟶ V) :
    (GLCSchemeModulePullback.pull (GLCAffineOverlapScheme.cover A B)).map
        (((invariantIso A B U.u).hom ≫ sheafMap A B f) ≫ (invariantIso A B V.u).inv) ≫ (recoverIso A B Ln (datum A B V.u)).hom =
      (recoverIso A B Ln (datum A B U.u)).hom ≫ (scale B f.val).hom := by
  let g : Ln ⟶ Ln := ModuleCat.ofHom (LinearMap.mulRight B f.val.val)
  have h : Preserves A B (datum A B U.u) (datum A B V.u) g.hom :=
    (GLCAffineCechHom.matches_iff A B (P := Ln) (Q := Ln) _ _ g).mp
      ((square_iff A B U.u V.u f.val).mpr f.property)
  rw [invariant_natural, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact GLCAffineCechRecovery.recoverIso_natural A B (P := Ln) (Q := Ln) g h

end Maps

/-- Trivial overlap and the tensor product are defined on the given frames. -/
def neutral : Gauge A B :=
  ⟨⟨1, map_one _, by
    have e := GLCRankOneGauge.coboundary_cocycle A B 1
    rw [GLCRankOneGauge.coboundary_one] at e
    exact e⟩⟩

private def pair (X Y : Gauge A B) : Gauge A B := ⟨product A B X.u Y.u⟩

private def pairMap {X X' Y Y' : Gauge A B} (f : X ⟶ X') (g : Y ⟶ Y') :
    pair A B X Y ⟶ pair A B X' Y' :=
  ⟨f.val * g.val, (product_reframe A B X.u Y.u f.val g.val).symm.trans
    (congrArg₂ (product A B) f.property g.property)⟩

private def same (X Y : Gauge A B) (h : X.u.coeff = Y.u.coeff) : X ≅ Y := by
  have e : X.u = Y.u := by
    suffices ∀ U V : Cocycle A B, U.coeff = V.coeff → U = V from this _ _ h
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl
    rfl
  exact {
    hom := ⟨1, (GLCRankOneGauge.reframe_one A B _).trans e⟩
    inv := ⟨1, (GLCRankOneGauge.reframe_one A B _).trans e.symm⟩
    hom_inv_id := Subtype.ext (one_mul (1 : Bˣ))
    inv_hom_id := Subtype.ext (one_mul (1 : Bˣ)) }

/-- Both objects and gauges tensor by multiplication. All structural
isomorphisms act by the identity unit in the chosen frames. -/
instance monoidal : MonoidalCategory (Gauge A B) where
  tensorObj := pair A B
  tensorUnit := neutral A B
  tensorHom := pairMap A B
  whiskerLeft X {_ _} g := pairMap A B (𝟙 X) g
  whiskerRight f Y := pairMap A B f (𝟙 Y)
  associator X Y Z := same A B _ _ (mul_assoc X.u.coeff Y.u.coeff Z.u.coeff)
  leftUnitor X := same A B _ _ (one_mul X.u.coeff)
  rightUnitor X := same A B _ _ (mul_one X.u.coeff)
  tensorHom_def f g := Subtype.ext
    (congrArg₂ (· * ·) (mul_one f.val).symm (one_mul g.val).symm)
  tensor_id _ _ := Subtype.ext (one_mul (1 : Bˣ))
  tensor_comp f g h k := Subtype.ext (mul_mul_mul_comm f.val h.val g.val k.val)
  whiskerLeft_id _ _ := Subtype.ext (one_mul (1 : Bˣ))
  id_whiskerRight _ _ := Subtype.ext (one_mul (1 : Bˣ))
  associator_naturality f g h := Subtype.ext
    ((mul_one _).trans ((mul_assoc f.val g.val h.val).trans (one_mul _).symm))
  leftUnitor_naturality f := Subtype.ext (mul_one (1 * f.val))
  rightUnitor_naturality f := Subtype.ext
    ((mul_one _).trans ((mul_one f.val).trans (one_mul _).symm))
  pentagon _ _ _ _ := Subtype.ext (show (1 : Bˣ) * 1 * (1 * (1 * 1)) = 1 * 1 by simp)
  triangle _ _ := Subtype.ext (one_mul ((1 : Bˣ) * 1))

instance symmetric : SymmetricCategory (Gauge A B) where
  braiding X Y := same A B _ _ (mul_comm X.u.coeff Y.u.coeff)
  braiding_naturality_right _ {_ _} f := Subtype.ext
    (show 1 * f.val * 1 = 1 * (f.val * 1) from mul_assoc ..)
  braiding_naturality_left f _ := Subtype.ext
    (show f.val * 1 * 1 = 1 * (1 * f.val) by simp)
  hexagon_forward _ _ _ := Subtype.ext
    (show (1 : Bˣ) * (1 * 1) = 1 * 1 * (1 * (1 * 1)) by simp)
  hexagon_reverse _ _ _ := Subtype.ext
    (show (1 : Bˣ) * (1 * 1) = 1 * 1 * (1 * (1 * 1)) by simp)
  symmetry _ _ := Subtype.ext (one_mul (1 : Bˣ))

section Coherence
open CategoryTheory.MonoidalCategory
variable (F : (Gauge A B) ⥤ ModuleCat.{u} A) (c : ∀ X, F.obj X →ₗ[A] B)
    (inj : ∀ X, Function.Injective (c X))
    (cm : ∀ {X Y : (Gauge A B)} (f : X ⟶ Y) (m : F.obj X), c Y (F.map f m) = c X m * (f.val : B))
    (t : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (ct : ∀ X Y (m : F.obj X) (n : F.obj Y),
      c (X ⊗ Y) ((t X Y).hom (m ⊗ₜ[A] n)) = c X m * c Y n)
    (e : 𝟙_ (ModuleCat.{u} A) ≅ F.obj (𝟙_ (Gauge A B)))
    (ce : ∀ a : A, c (𝟙_ (Gauge A B)) (e.hom a) = algebraMap A B a)

/-- Both naturality squares, the associativity diagram and both unit
diagrams, for the actual global sections functor. -/
private def structureOf : (F).CoreMonoidal where
  εIso := e
  μIso := t
  μIso_hom_natural_left {X Y} f Z := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    apply inj (Y ⊗ Z)
    change c _ ((t Y Z).hom (((F).map f m) ⊗ₜ[A] n)) =
      c _ ((F).map (f ▷ Z) ((t X Z).hom (m ⊗ₜ[A] n)))
    rw [ct, cm, cm, ct, show (f ▷ Z).val = f.val * 1 from rfl,
      mul_one, mul_right_comm]
  μIso_hom_natural_right {X Y} Z f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    apply inj (Z ⊗ Y)
    change c _ ((t Z Y).hom (m ⊗ₜ[A] (F).map f n)) =
      c _ ((F).map (Z ◁ f) ((t Z X).hom (m ⊗ₜ[A] n)))
    rw [ct, cm, cm, ct, show (Z ◁ f).val = 1 * f.val from rfl,
      one_mul, mul_assoc]
  associativity X Y Z := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro m n o
    apply inj (X ⊗ Y ⊗ Z)
    change c _ ((F).map (α_ X Y Z).hom
      ((t (X ⊗ Y) Z).hom ((t X Y).hom (m ⊗ₜ[A] n) ⊗ₜ[A] o))) =
      c _ ((t X (Y ⊗ Z)).hom (m ⊗ₜ[A] (t Y Z).hom (n ⊗ₜ[A] o)))
    rw [cm, ct, ct, ct, ct,
      show (α_ X Y Z).hom.val = 1 from rfl, Units.val_one, mul_one, mul_assoc]
  left_unitality X := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a m
    apply inj X
    change c X ((a : A) • m) =
      c X ((F).map (λ_ X).hom
        ((t (𝟙_ (Gauge A B)) X).hom ((e).hom a ⊗ₜ[A] m)))
    rw [cm, ct, ce, show (λ_ X).hom.val = 1 from rfl,
      Units.val_one, mul_one, map_smul, Algebra.smul_def]
    rfl
  right_unitality X := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m a
    apply inj X
    change c X ((a : A) • m) =
      c X ((F).map (ρ_ X).hom
        ((t X (𝟙_ (Gauge A B))).hom (m ⊗ₜ[A] (e).hom a)))
    rw [cm, ct, ce, show (ρ_ X).hom.val = 1 from rfl,
      Units.val_one, mul_one, map_smul, Algebra.smul_def, mul_comm]
    rfl


include inj cm ct in
private theorem symmetry (X Y : Gauge A B) :
    (t X Y).hom ≫ F.map (β_ X Y).hom =
    (β_ (F.obj X) (F.obj Y)).hom ≫ (t Y X).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  apply inj (Y ⊗ X)
  change c _ (F.map (β_ X Y).hom ((t X Y).hom (m ⊗ₜ[A] n))) =
    c _ ((t Y X).hom (n ⊗ₜ[A] m))
  rw [cm, ct, ct, show (β_ X Y).hom.val = 1 from rfl,
    Units.val_one, mul_one, mul_comm]

end Coherence

section Duality
variable (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
  (c : M →ₗ[A] B) (d : N →ₗ[A] B) (hc : Function.Injective c) (hd : Function.Injective d)
  (e : M ⊗[A] N ≃ₗ[A] A)
  (he : ∀ x y, algebraMap A B (e (x ⊗ₜ[A] y)) = c x * d y)

/- Use the inverse image of 1 as a finite coevaluation tensor. -/
include hc hd he in
private theorem perfect : Function.Bijective (TensorProduct.curry e.toLinearMap).flip := by
  obtain ⟨k, m, n, h⟩ := GLCAffineFiniteProjective.exists_sum_tmul A M N (e.symm 1)
  have one : ∑ i, e (m i ⊗ₜ[A] n i) = 1 := by
    rw [← map_sum, ← h, LinearEquiv.apply_symm_apply]
  let g : (M →ₗ[A] A) → N := fun f => ∑ i, f (m i) • n i
  refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · intro y
    change ∑ i, e (m i ⊗ₜ[A] y) • n i = y
    calc
      _ = ∑ i, e (m i ⊗ₜ[A] n i) • y := by
        apply Finset.sum_congr rfl
        intro i _
        apply hd
        rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, he, he, mul_right_comm]
      _ = y := by rw [← Finset.sum_smul, one, one_smul]
  · intro f
    apply LinearMap.ext
    intro x
    change e (x ⊗ₜ[A] ∑ i, f (m i) • n i) = f x
    rw [TensorProduct.tmul_sum, map_sum]
    calc
      _ = ∑ i, f (e (m i ⊗ₜ[A] n i) • x) := by
        apply Finset.sum_congr rfl
        intro i _
        have eq : e (m i ⊗ₜ[A] n i) • x = e (x ⊗ₜ[A] n i) • m i := by
          apply hc
          rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, he, he]
          ac_rfl
        rw [eq, TensorProduct.tmul_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      _ = f x := by rw [← map_sum, ← Finset.sum_smul, one, one_smul]

end Duality

section Model
open CategoryTheory.MonoidalCategory
local notation "G" => Gauge A B
variable [Module.FaithfullyFlat A B]
private theorem neutral_iff (b : B) :
    b ∈ I[(neutral A B).u] ↔ ∃! a : A, algebraMap A B a = b := by
  change (datum A B (neutral A B).u).rho b = (1 : B) ⊗ₜ[A] b ↔ _
  rw [datum_rho, show ((neutral A B).u.coeff : B ⊗[A] B) = 1 from rfl, mul_one]
  exact eq_comm.trans (GLCAmitsur.equalizer A B b)

private def scalar : A ≃ₗ[A] I[(neutral A B).u] :=
  LinearEquiv.ofBijective ((Algebra.linearMap A B).codRestrict _ (fun a =>
    (neutral_iff A B _).mpr ⟨a, rfl, fun _ h => GLCAmitsur.scalar_injective A B h⟩))
    ⟨fun _ _ h => GLCAmitsur.scalar_injective A B (congrArg Subtype.val h), by
      intro b
      obtain ⟨a, ha, _⟩ := (neutral_iff A B b.val).mp b.property
      exact ⟨a, Subtype.ext ha⟩⟩

variable (H : Gauge A B ⥤ ModuleCat.{u} A)
    (s : ∀ X : Gauge A B, H.obj X ≃ₗ[A] GLCAmitsurCoaction.invariants A B B (datum A B X.u))

private def coordinate (X : G) : H.obj X →ₗ[A] B :=
  (GLCAmitsurCoaction.invariants A B B (datum A B X.u)).subtype.comp (s X).toLinearMap

omit [Module.FaithfullyFlat A B] in
private theorem coordinate_inj (X : G) : Function.Injective (coordinate A B H s X) :=
  fun _ _ e => (s X).injective (Subtype.ext e)

private def tensorator (X Y : G) : H.obj X ⊗ H.obj Y ≅ H.obj (X ⊗ Y) :=
  ((TensorProduct.congr (s X) (s Y)).trans
    ((tensorIso A B X.u Y.u).trans (s (X ⊗ Y)).symm)).toModuleIso

private theorem coordinate_tensor (X Y : G) (m : H.obj X) (n : H.obj Y) :
    coordinate A B H s (X ⊗ Y) ((tensorator A B H s X Y).hom (m ⊗ₜ[A] n)) =
    coordinate A B H s X m * coordinate A B H s Y n := by
  change (s (X ⊗ Y) ((s (X ⊗ Y)).symm (tensorIso A B X.u Y.u
    ((TensorProduct.congr (s X) (s Y)) (m ⊗ₜ[A] n))))).val = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, tensorIso_tmul]
  rfl

private def unitor : 𝟙_ (ModuleCat.{u} A) ≅ H.obj (𝟙_ G) :=
  ((scalar A B).trans (s (𝟙_ G)).symm).toModuleIso

private theorem coordinate_unit (a : A) :
    coordinate A B H s (𝟙_ G) ((unitor A B H s).hom a) = algebraMap A B a :=
  congrArg Subtype.val ((s (𝟙_ G)).apply_symm_apply (scalar A B a))

end Model

section Pairing
open CategoryTheory.MonoidalCategory
local notation "G" => Gauge A B

/-- Inverting the cocycle gives a tensor inverse on the chosen cover. -/
def dual (X : G) : G := ⟨GLCRankOneUnitCocycle.inverse A B X.u⟩

def cancel (X : G) : X ⊗ dual A B X ≅ 𝟙_ G :=
  same A B _ _ (mul_inv_cancel X.u.coeff)

variable (F : (Gauge A B) ⥤ ModuleCat.{u} A) (c : ∀ X, F.obj X →ₗ[A] B)
    (inj : ∀ X, Function.Injective (c X))
    (cm : ∀ {X Y : (Gauge A B)} (f : X ⟶ Y) (m : F.obj X), c Y (F.map f m) = c X m * (f.val : B))
    (t : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (ct : ∀ X Y (m : F.obj X) (n : F.obj Y),
      c (X ⊗ Y) ((t X Y).hom (m ⊗ₜ[A] n)) = c X m * c Y n)
    (e : 𝟙_ (ModuleCat.{u} A) ≅ F.obj (𝟙_ (Gauge A B)))
    (ce : ∀ a : A, c (𝟙_ (Gauge A B)) (e.hom a) = algebraMap A B a)

private def pairing (X : G) : F.obj X ⊗[A] F.obj (dual A B X) ≃ₗ[A] A :=
  (t X (dual A B X) ≪≫ F.mapIso (cancel A B X) ≪≫ e.symm).toLinearEquiv

include cm ct ce in
private theorem pairing_tmul (X : G) (m : F.obj X) (n : F.obj (dual A B X)) :
    algebraMap A B (pairing A B F t e X (m ⊗ₜ[A] n)) =
      c X m * c (dual A B X) n := by
  rw [← ce]
  let y := F.map (cancel A B X).hom ((t X (dual A B X)).hom (m ⊗ₜ[A] n))
  have h : e.hom (e.inv y) = y := ConcreteCategory.congr_hom e.inv_hom_id y
  change c (𝟙_ G) (e.hom (e.inv y)) = _
  rw [h]
  dsimp only [y]
  rw [cm, ct, show (cancel A B X).hom.val = 1 from rfl, Units.val_one, mul_one]

end Pairing

section Global
open CategoryTheory.MonoidalCategory
variable [Module.FaithfullyFlat A B]
local notation "G" => Gauge A B
local notation "F" => gamma A B

private def frame (X : G) : (F).obj X ≃ₗ[A] I[X.u] := sections A B X.u
local notation "S" => frame A B
local notation "c" => coordinate A B (F) (S)
local notation "t" => tensorator A B (F) (S)
local notation "e" => unitor A B (F) (S)

private theorem frame_map {X Y : G} (f : X ⟶ Y) (m : (F).obj X) :
    (c) Y ((F).map f m) = (c) X m * (f.val : B) :=
  sections_map A B f m

/-- Strong symmetric comparison with the given tensor of descended sections. -/
def comparison : (F).CoreMonoidal :=
  structureOf A B (F) (c) (coordinate_inj A B (F) (S)) (frame_map A B)
    (t) (coordinate_tensor A B (F) (S)) (e) (coordinate_unit A B (F) (S))

instance strong : (F).Monoidal := (comparison A B).toMonoidal

instance braided : (F).Braided where
  braided := symmetry A B (F) (c) (coordinate_inj A B (F) (S)) (frame_map A B)
    (t) (coordinate_tensor A B (F) (S))

theorem tensor_comparison (X Y : G) :
    Functor.LaxMonoidal.μ (F) X Y = (tensorSections A B X.u Y.u).toModuleIso.hom := rfl

/-- The descended evaluation is the tensorator followed by the cancellation
gauge and the inverse unit comparison. -/
def evaluation (X : G) : (F).obj X ⊗[A] (F).obj (dual A B X) ≃ₗ[A] A :=
  pairing A B (F) (t) (e) X

theorem evaluation_tmul (X : G) (m : (F).obj X) (n : (F).obj (dual A B X)) :
    algebraMap A B (evaluation A B X (m ⊗ₜ[A] n)) =
      (sections A B X.u m).val * (sections A B (dual A B X).u n).val :=
  pairing_tmul A B (F) (c) (frame_map A B) (t) (coordinate_tensor A B (F) (S))
    (e) (coordinate_unit A B (F) (S)) X m n

/-- Sections descended from the inverse cocycle are the linear dual. -/
def dualSections (X : G) :
    (F).obj (dual A B X) ≃ₗ[A] ((F).obj X →ₗ[A] A) :=
  LinearEquiv.ofBijective (TensorProduct.curry (evaluation A B X).toLinearMap).flip
    (perfect A B _ _ ((c) X) ((c) (dual A B X))
      (coordinate_inj A B (F) (S) X) (coordinate_inj A B (F) (S) (dual A B X))
      (evaluation A B X) (evaluation_tmul A B X))

end Global

end
end GLCAffinePicard

/-!
# Degree on the signed two-chart projective line

Classify `Twist.Datum` with locally free chart sheaves of rank one over
a field. Equivalence uses sheaf isomorphisms commuting with every change
map. The degree reads the exponent of the infinity-to-zero transition.
This calculation concerns gluing data on the specified cover.
-/

namespace GLCProjectiveDegree
open CategoryTheory Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback GLCSchemeModuleScalar
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
open LaurentPolynomial (T)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 768
variable {k : Type u} [Field k]

local notation "Cₗ" => LaurentPolynomial.C

/-- Clearing the two denominators turns a Laurent unit and its inverse into
polynomial factors of a power of X. -/
theorem monomial (g : (LaurentPolynomial k)ˣ) :
    ∃ z : ℤ, ∃ c : kˣ, g.val = Cₗ c.val * T z := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow g.val
  obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow g.inv
  have h : p * q = X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, toLaurent_X_pow, Nat.cast_add, LaurentPolynomial.T_add,
      mul_mul_mul_comm, g.val_inv, one_mul]
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow Polynomial.prime_X (n + m)).mp
    (show p ∣ X ^ (n + m) from ⟨q, h.symm⟩)
  obtain ⟨v, hv⟩ := hj.symm
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨j - (n : ℤ), hc.unit, ?_⟩
  change g.val = Cₗ c * _
  rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, ← toLaurent_X_pow,
    ← toLaurent_C, ← map_mul, he, mul_comm v.val, hv, hp, mul_assoc,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

def exponent (g : (LaurentPolynomial k)ˣ) : ℤ := (monomial g).choose

theorem exponent_of_eq {g : (LaurentPolynomial k)ˣ} {z : ℤ} {c : kˣ}
    (h : g.val = Cₗ c.val * T z) : exponent g = z := by
  obtain ⟨d, hd⟩ := (monomial g).choose_spec
  have e := congrArg LaurentPolynomial.degree (hd.symm.trans h)
  rw [LaurentPolynomial.degree_C_mul_T _ _ d.ne_zero,
      LaurentPolynomial.degree_C_mul_T _ _ c.ne_zero] at e
  exact WithBot.coe_eq_coe.mp e

theorem exponent_mul (g h : (LaurentPolynomial k)ˣ) :
    exponent (g * h) = exponent g + exponent h := by
  obtain ⟨c, hc⟩ := (monomial g).choose_spec
  obtain ⟨d, hd⟩ := (monomial h).choose_spec
  apply exponent_of_eq (c := c * d)
  rw [Units.val_mul, Units.val_mul, hc, hd, map_mul, LaurentPolynomial.T_add, mul_mul_mul_comm]
  rfl

theorem exponent_eq_iff (g h : (LaurentPolynomial k)ˣ) :
    exponent g = exponent h ↔ ∃ c : kˣ, g.val * Cₗ c.val = h.val := by
  obtain ⟨a, ha⟩ := (monomial g).choose_spec
  change g.val = Cₗ a.val * T (exponent g) at ha
  constructor
  · intro e
    obtain ⟨b, hb⟩ := (monomial h).choose_spec
    refine ⟨a⁻¹ * b, ?_⟩
    rw [ha, hb, e, mul_right_comm, ← map_mul, ← Units.val_mul, mul_inv_cancel_left]
    rfl
  · rintro ⟨c, hc⟩
    symm
    apply exponent_of_eq (c := a * c)
    rw [← hc, ha, mul_right_comm, Units.val_mul, map_mul]

local notation "𝒪₁" Z => SheafOfModules.unit (Scheme.ringCatSheaf Z)
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)

open GLCAffineTildeLocalQuotient GLCAffineBundle

/-- No chart basis is supplied. Projectivity embeds the finite module
in a free one, hence it is free over the PID k[X]. -/
def affineFrame (F : (A₀).Modules) (h : LocallyFree F)
    (r : ∀ p, rank k[X] F p = 1) : F ≅ (𝒪₁ A₀) := by
  let e := GLCAffineFractions.presentation F
    ((GLCAffineQCoh.iff_fractions F).mp (qc_of_local h))
  obtain ⟨hf, hp⟩ := (local_iff _ e).mp h
  haveI : NoZeroSMulDivisors k[X] (Global F) := by
    obtain ⟨s, hs⟩ := Module.projective_def.mp hp
    constructor
    intro a m hm
    have he : a • s m = 0 := by rw [← map_smul, hm, map_zero]
    exact (smul_eq_zero.mp he).imp_right (fun h' => hs.injective (h'.trans (map_zero s).symm))
  haveI : Module.Free k[X] (Global F) := Module.free_of_finite_type_torsion_free'
  let p : PrimeSpectrum k[X] := ⟨⊥, Ideal.bot_prime⟩
  haveI : p.asIdeal.IsPrime := p.isPrime
  have hr := r p
  unfold rank Module.rankAtStalk at hr
  rw [(LocalizedModule.equivTensorProduct p.asIdeal.primeCompl (Global F)).finrank_eq,
    Module.finrank_baseChange] at hr
  exact e.symm ≪≫ GLCAffineTildeUnit.frameIso (M := Global F)
    (LinearEquiv.ofFinrankEq (R := k[X]) (Global F) k[X] (by rw [hr, Module.finrank_self]))

section Scalars
variable {Z : Scheme.{u}}

private theorem scalar_comp (a b : Γ(Z, ⊤)) : scalar a ≫ scalar b = scalar (a * b) := by
  apply ((𝒪₁ Z).unitHomEquiv.trans (sectionsTop _)).injective
  change (scalar b).val.app (op (⊤ : Z.Opens))
      ((scalar a).val.app (op (⊤ : Z.Opens)) (1 : Γ(Z, ⊤))) =
    (scalar (a * b)).val.app (op (⊤ : Z.Opens)) (1 : Γ(Z, ⊤))
  rw [scalar_atOne, scalar_atOne, scalar_app]
  change a * Z.presheaf.map (𝟙 _) b = a * b
  rw [Z.presheaf.map_id]
  rfl

private theorem scalar_one' : scalar (1 : Γ(Z, ⊤)) = 𝟙 (𝒪₁ Z) := by
  apply ((𝒪₁ Z).unitHomEquiv.trans (sectionsTop _)).injective
  exact scalar_atOne _

private theorem scalar_injective : Function.Injective (scalar (Z := Z)) :=
  ((𝒪₁ Z).unitHomEquiv.trans (sectionsTop _)).symm.injective

private def scaleBy (u : Γ(Z, ⊤)ˣ) : (𝒪₁ Z) ≅ (𝒪₁ Z) where
  hom := scalar u.val
  inv := scalar u.inv
  hom_inv_id := by rw [scalar_comp, u.val_inv, scalar_one']
  inv_hom_id := by rw [scalar_comp, u.inv_val, scalar_one']

private theorem readScalar (e : (𝒪₁ Z) ≅ (𝒪₁ Z)) :
    ∃ u : Γ(Z, ⊤)ˣ, e.hom = scalar u.val := by
  let t := (𝒪₁ Z).unitHomEquiv.trans (sectionsTop _)
  have h (f : (𝒪₁ Z) ⟶ (𝒪₁ Z)) : scalar (t f) = f := t.symm_apply_apply f
  refine ⟨⟨t e.hom, t e.inv, ?_, ?_⟩, (h _).symm⟩
  · apply scalar_injective
    rw [← scalar_comp, h, h, e.hom_inv_id, scalar_one']
  · apply scalar_injective
    rw [← scalar_comp, h, h, e.inv_hom_id, scalar_one']

end Scalars

local notation "ι₀" => Side.zero
local notation "ι∞" => Side.infinity
local notation "πₐ" i => projection k i

variable {D E : Datum k}

abbrev Frames (D : Datum k) := ∀ i, D.obj i ≅ (𝒪₁ A₀)

def onOverlap (d : Frames D) (i : Side.{u}) :
    (pull (πₐ i)).obj (D.obj i) ≅ (𝒪₁ W₀) :=
  (pull (πₐ i)).mapIso (d i) ≪≫ pullUnitIso (πₐ i)

private theorem readChange (d : Frames D) :
    ∃ u : Γ(W₀, ⊤)ˣ, (D.change ι∞ ι₀).hom ≫ (onOverlap d ι₀).hom =
      (onOverlap d ι∞).hom ≫ scalar u.val := by
  obtain ⟨u, hu⟩ := readScalar ((onOverlap d ι∞).symm ≪≫ D.change ι∞ ι₀ ≪≫ onOverlap d ι₀)
  refine ⟨u, ?_⟩
  rw [← hu, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.trans_hom]

/-- Actual transition from infinity to zero in the given coordinates. -/
def entry (d : Frames D) : (LaurentPolynomial k)ˣ :=
  Units.map (coeff k).toMonoidHom (readChange d).choose

private theorem entry_spec (d : Frames D) :
    (D.change ι∞ ι₀).hom ≫ (onOverlap d ι₀).hom =
      (onOverlap d ι∞).hom ≫ scalar ((coeff k).symm (entry d).val) := by
  change _ = _ ≫ scalar ((coeff k).symm (coeff k (readChange d).choose.val))
  rw [RingEquiv.symm_apply_apply]
  exact (readChange d).choose_spec

def standard (k : Type u) [Field k] (z : ℤ) : Frames (twist k z) :=
  fun _ => GLCAffineTildeUnit.frameIso (M := ModuleCat.of k[X] k[X]) (LinearEquiv.refl _ _)

theorem entry_standard (k : Type u) [Field k] (z : ℤ) :
    entry (standard k z) = LogClass.transition k z := by
  apply Units.ext
  change _ = LogClass.entry k z 1
  rw [LogClass.entry_one]
  apply (coeff k).symm.injective
  apply scalar_injective
  apply (cancel_epi (onOverlap (standard k z) ι∞).hom).mp
  rw [← entry_spec]
  exact change_frame k z

def deg (d : Frames D) : ℤ := exponent (entry d)

theorem deg_standard (k : Type u) [Field k] (z : ℤ) : deg (standard k z) = z := by
  rw [deg, entry_standard]
  apply exponent_of_eq (c := (1 : kˣ))
  change LogClass.entry k z 1 = Cₗ (1 : k) * _
  rw [LogClass.entry_one, map_one, one_mul]

abbrev Changes (D E : Datum k) := ∀ i, D.obj i ≅ E.obj i

/-- Commutation with all the given geometric transition maps. -/
def Compatible (f : Changes D E) : Prop :=
  ∀ i j, (D.change i j).hom ≫ (pull (πₐ j)).map (f j).hom =
    (pull (πₐ i)).map (f i).hom ≫ (E.change i j).hom

def Equivalent (D E : Datum k) := ∃ f : Changes D E, Compatible f

private theorem compatible_iff (f : Changes D E) : Compatible f ↔
    (D.change ι∞ ι₀).hom ≫ (pull (πₐ ι₀)).map (f ι₀).hom =
    (pull (πₐ ι∞)).map (f ι∞).hom ≫ (E.change ι∞ ι₀).hom := by
  refine ⟨fun h => h _ _, fun h i j => ?_⟩
  cases i <;> cases j
  · rw [D.identity, E.identity, Category.id_comp, Category.comp_id]
  · apply (cancel_epi (D.change ι∞ ι₀).hom).mp
    rw [← Category.assoc, D.cocycle, D.identity, Category.id_comp,
      ← Category.assoc, h, Category.assoc, E.cocycle, E.identity, Category.comp_id]
  · exact h
  · rw [D.identity, E.identity, Category.id_comp, Category.comp_id]

private def constant (c : kˣ) : Γ(A₀, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of k[X])).symm.commRingCatIsoToRingEquiv.toMonoidHom
    (Units.map Polynomial.C.toMonoidHom c)

private theorem constant_exhaust (u : Γ(A₀, ⊤)ˣ) : ∃ c : kˣ, u = constant c := by
  let r := (Scheme.ΓSpecIso (CommRingCat.of k[X])).commRingCatIsoToRingEquiv
  have h : IsUnit (r u.val : k[X]) := u.isUnit.map r
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp h
  refine ⟨hc.unit, Units.ext ?_⟩
  change u.val = r.symm (Polynomial.C c)
  rw [he, RingEquiv.symm_apply_apply]

private theorem constant_pull (i : Side.{u}) (c : kˣ) :
    (πₐ i).appTop (constant c).val = (coeff k).symm (Cₗ c.val) := by
  apply (coeff k).injective
  rw [RingEquiv.apply_symm_apply]
  change coordinates k (πₐ i) (Polynomial.C c.val) = _
  cases i
  · exact (first_polynomial k _).trans (Polynomial.toLaurent_C _)
  · exact (second_polynomial k _).trans (by rw [toLaurent_C, LaurentPolynomial.invert_C])

/-- Chart coordinates of an actual sheaf isomorphism. -/
def Represents (d : Frames D) (e : Frames E) (f : Changes D E) (c : Side.{u} → kˣ) :=
  ∀ i, (f i).hom ≫ (e i).hom = (d i).hom ≫ scalar (constant (c i)).val

theorem represents_exists (d : Frames D) (e : Frames E) (f : Changes D E) :
    ∃ c, Represents d e f c := by
  suffices h : ∀ i, ∃ c : kˣ, (f i).hom ≫ (e i).hom =
      (d i).hom ≫ scalar (constant c).val by
    choose c hc using h
    exact ⟨c, hc⟩
  intro i
  obtain ⟨u, hu⟩ := readScalar ((d i).symm ≪≫ f i ≪≫ e i)
  obtain ⟨c, rfl⟩ := constant_exhaust u
  refine ⟨c, ?_⟩
  rw [← hu, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.trans_hom]

def gauge (d : Frames D) (e : Frames E) (c : Side.{u} → kˣ) : Changes D E :=
  fun i => d i ≪≫ scaleBy (constant (c i)) ≪≫ (e i).symm

theorem represents_gauge (d : Frames D) (e : Frames E) (c : Side.{u} → kˣ) :
    Represents d e (gauge d e c) c := by
  intro i
  rw [gauge, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem represents_pull {d : Frames D} {e : Frames E} {f : Changes D E}
    {c : Side.{u} → kˣ} (h : Represents d e f c) (i : Side.{u}) :
    (pull (πₐ i)).map (f i).hom ≫ (onOverlap e i).hom =
      (onOverlap d i).hom ≫ scalar ((coeff k).symm (Cₗ (c i).val)) := by
  change _ ≫ (pull (πₐ i)).map (e i).hom ≫ (pullUnitIso (πₐ i)).hom =
    ((pull (πₐ i)).map (d i).hom ≫ (pullUnitIso (πₐ i)).hom) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, h i, Functor.map_comp, Category.assoc,
    pullUnitIso_scalar, constant_pull, Category.assoc]

/-- The full overlap condition, in infinity-to-zero orientation. -/
theorem gauge_iff {d : Frames D} {e : Frames E} {f : Changes D E}
    {c : Side.{u} → kˣ} (h : Represents d e f c) :
    Compatible f ↔ (entry d).val * Cₗ (c ι₀).val = Cₗ (c ι∞).val * (entry e).val := by
  rw [compatible_iff, ← cancel_mono (onOverlap e ι₀).hom, Category.assoc, Category.assoc,
    represents_pull h ι₀, entry_spec, ← Category.assoc, ← Category.assoc _ (onOverlap e ι∞).hom,
    entry_spec, represents_pull h ι∞, Category.assoc, Category.assoc,
    cancel_epi, scalar_comp, scalar_comp, scalar_injective.eq_iff, ← map_mul,
    ← map_mul, (coeff k).symm.injective.eq_iff]

theorem equivalent_iff (d : Frames D) (e : Frames E) :
    Equivalent D E ↔ deg d = deg e := by
  rw [deg, deg, exponent_eq_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := represents_exists d e f
    refine ⟨c ι₀ * (c ι∞)⁻¹, ?_⟩
    rw [Units.val_mul, map_mul, ← mul_assoc, (gauge_iff hc).mp hf,
      mul_right_comm, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  · rintro ⟨a, ha⟩
    let c : Side.{u} → kˣ := fun i => match i with | .zero => a | .infinity => 1
    refine ⟨gauge d e c, (gauge_iff (represents_gauge d e c)).mpr ?_⟩
    change (entry d).val * Cₗ a.val = Cₗ (1 : k) * _
    rw [ha, map_one, one_mul]

/-- Local finite freeness on each affine chart, with rank one at every
prime. This condition contains no choice of chart trivializations. -/
def IsLine (D : Datum k) : Prop :=
  ∀ i, LocallyFree (D.obj i) ∧ ∀ p, rank k[X] (D.obj i) p = 1

def framesOfLine (h : IsLine D) : Frames D :=
  fun i => affineFrame (D.obj i) (h i).1 (h i).2

theorem isLine_of_frames (d : Frames D) : IsLine D := by
  intro i
  let M := ModuleCat.of k[X] k[X]
  let v : ModuleCat.tilde M ≅ D.obj i :=
    GLCAffineTildeUnit.frameIso (M := M) (LinearEquiv.refl _ _) ≪≫ (d i).symm
  refine ⟨(local_iff M v).mpr ⟨inferInstance, inferInstance⟩, fun p => ?_⟩
  let m : Global (D.obj i) ≅ M :=
    (GLCAffineQCoh.affine k[X]).fullyFaithfulFunctor.preimageIso
      (InducedCategory.isoMk
        (GLCAffineFractions.presentation _ (GLCAffineFractions.of_presentation _ v) ≪≫ v.symm))
  refine (rank_congr k[X] m p).trans ?_
  unfold Module.rankAtStalk
  rw [(LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).finrank_eq,
    Module.finrank_baseChange]
  exact Module.finrank_self _

theorem deg_independent (d e : Frames D) : deg d = deg e :=
  (equivalent_iff d e).mp ⟨fun _ => Iso.refl _, by
    intro i j
    rw [Iso.refl_hom, Iso.refl_hom, (pull (πₐ j)).map_id, (pull (πₐ i)).map_id,
      Category.id_comp, Category.comp_id]⟩

/-- Every rank-one datum on this cover is equivalent, by actual
compatible sheaf isomorphisms, to a unique integer twist. -/
theorem classify (h : IsLine D) : ∃! z : ℤ, Equivalent D (twist k z) := by
  let d := framesOfLine h
  refine ⟨deg d, (equivalent_iff d (standard k _)).mpr (deg_standard k _).symm, ?_⟩
  intro z hz
  exact (deg_standard k z).symm.trans ((equivalent_iff d (standard k z)).mp hz).symm

theorem twists_iff (k : Type u) [Field k] (m n : ℤ) :
    Equivalent (twist k m) (twist k n) ↔ m = n := by
  rw [equivalent_iff (standard k m) (standard k n), deg_standard, deg_standard]

/-- In the two coordinates, glue regular chart modules by an arbitrary
Laurent unit. The second projection already incorporates inversion. -/
def fromUnit (g : (LaurentPolynomial k)ˣ) : Datum k :=
  let r := scaleBy (Z := W₀) (Units.map (coeff k).symm.toMonoidHom g)
  let a : ∀ i, restricted k i ≅ (𝒪₁ W₀) := fun i => match i with
    | .zero => trivial (πₐ ι₀)
    | .infinity => trivial (πₐ ι∞) ≪≫ r
  { obj := fun _ => chartLine k
    change := fun i j => a i ≪≫ (a j).symm
    identity := fun i => (a i).hom_inv_id
    cocycle := by
      intro i j l
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc] }

def coordinatesOfUnit (g : (LaurentPolynomial k)ˣ) : Frames (fromUnit g) :=
  fun _ => GLCAffineTildeUnit.frameIso (M := ModuleCat.of k[X] k[X]) (LinearEquiv.refl _ _)

theorem entry_fromUnit (g : (LaurentPolynomial k)ˣ) : entry (coordinatesOfUnit g) = g := by
  apply Units.ext
  apply (coeff k).symm.injective
  apply scalar_injective
  apply (cancel_epi (onOverlap (coordinatesOfUnit g) ι∞).hom).mp
  rw [← entry_spec]
  change (((trivial (πₐ ι∞)).hom ≫ scalar ((coeff k).symm g.val)) ≫
      (trivial (πₐ ι₀)).inv) ≫ (trivial (πₐ ι₀)).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The product transition in tensor frames, up to the same geometric
equivalence. In particular it is independent of both frame choices. -/
theorem product_twist (d : Frames D) (e : Frames E) (z : ℤ) :
    Equivalent (fromUnit (entry d * entry e)) (twist k z) ↔ deg d + deg e = z := by
  rw [equivalent_iff (coordinatesOfUnit _) (standard k z), deg_standard,
    deg, entry_fromUnit, exponent_mul]
  rfl

local notation "L₀" => LaurentPolynomial k

/-- Multiplication identifies the tensor of the two overlap actions
with the transition used in the product. -/
theorem tensor_entry (d : Frames D) (e : Frames E) :
    (TensorProduct.congr
      (LinearEquiv.smulOfUnit (entry d) : L₀ ≃ₗ[L₀] L₀)
      (LinearEquiv.smulOfUnit (entry e) : L₀ ≃ₗ[L₀] L₀)).trans
        (TensorProduct.lid L₀ L₀) =
    (TensorProduct.lid L₀ L₀).trans
      (LinearEquiv.smulOfUnit (entry (coordinatesOfUnit (entry d * entry e)))) := by
  rw [entry_fromUnit]
  apply LinearEquiv.ext
  intro v
  obtain ⟨x, rfl⟩ := (TensorProduct.lid L₀ L₀).symm.surjective v
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  change ((entry d).val * 1) * ((entry e).val * x) = ((entry d).val * (entry e).val) * x
  rw [mul_one, mul_assoc]

end
end GLCProjectiveDegree
