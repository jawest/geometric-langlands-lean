import GLCAffineFractions
import GLCAffineCechCategory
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
