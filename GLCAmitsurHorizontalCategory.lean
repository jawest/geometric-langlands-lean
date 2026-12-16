import GLCAmitsurCommutator
import GLCAmitsurModuleCategory

/-!
# Affine descent for connections in two chosen commuting directions

Morphisms intertwine both operators. Upstairs we also require a specified
Amitsur coaction horizontal for each operator and preserved by every map.
-/

open CategoryTheory TensorProduct GLCAmitsurConnection GLCAmitsurRoundTrip
open GLCAmitsurCoaction (invariants)
open GLCAmitsurEffective (canonical recover recover_compatible)
open GLCAmitsurModuleCategory (Coact)

namespace GLCAmitsurHorizontalCategory
noncomputable section
universe w u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-- Two specified commuting scalar derivations. -/
structure Directions (k : Type w) (A : Type u) [CommRing k] [CommRing A] [Algebra k A] where
  first : Derivation k A A
  second : Derivation k A A
  comm : Function.Commute first second

variable {k : Type w} {A : Type u} {B : Type v}
  [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {d : Directions k A} {e : Directions k B}

/-- Modules whose two connection operators commute. -/
structure Base (d : Directions k A) where
  carrier : Type v
  [group : AddCommGroup carrier]
  [modk : Module k carrier]
  [modA : Module A carrier]
  [tower : IsScalarTower k A carrier]
  first : Connection d.first carrier
  second : Connection d.second carrier
  comm : Function.Commute first.op second.op

attribute [instance] Base.group Base.modk Base.modA Base.tower

@[ext] structure BaseHom (M N : Base.{w,u,v} d) where
  hom : M.carrier →ₗ[A] N.carrier
  first : Function.Semiconj hom M.first.op N.first.op
  second : Function.Semiconj hom M.second.op N.second.op

instance baseCategory : Category (Base.{w,u,v} d) where
  Hom := BaseHom
  id _ := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.hom.comp f.hom,
    fun x => (congrArg g.hom (f.first x)).trans (g.first _),
    fun x => (congrArg g.hom (f.second x)).trans (g.second _)⟩

/-- Both scalar derivations extend along the given algebra map. -/
structure Compatible (d : Directions k A) (e : Directions k B) [Algebra A B] : Prop where
  first : ∀ a, e.first (algebraMap A B a) = algebraMap A B (d.first a)
  second : ∀ a, e.second (algebraMap A B a) = algebraMap A B (d.second a)

variable [Algebra A B] [IsScalarTower k A B]

/-- Commuting operators on a coaction module, with both horizontal squares. -/
structure Cover (h : Compatible d e) where
  obj : Coact A B
  [modk : Module k obj.carrier]
  [ka : IsScalarTower k A obj.carrier]
  [kb : IsScalarTower k B obj.carrier]
  first : Connection e.first obj.carrier
  second : Connection e.second obj.carrier
  comm : Function.Commute first.op second.op
  horizontal₁ : Horizontal h.first obj.datum first
  horizontal₂ : Horizontal h.second obj.datum second

attribute [instance] Cover.modk Cover.ka Cover.kb

variable {h : Compatible d e}

@[ext] structure CoverHom (P Q : Cover h) where
  hom : GLCAmitsurModuleCategory.Hom P.obj Q.obj
  first : Function.Semiconj hom.hom P.first.op Q.first.op
  second : Function.Semiconj hom.hom P.second.op Q.second.op

instance coverCategory : Category (Cover h) where
  Hom := CoverHom
  id P := ⟨⟨LinearMap.id, preserves_id A B P.obj.datum⟩, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨⟨g.hom.hom.comp f.hom.hom, preserves_comp A B f.hom.comm g.hom.comm⟩,
    fun x => (congrArg g.hom.hom (f.first x)).trans (g.first _),
    fun x => (congrArg g.hom.hom (f.second x)).trans (g.second _)⟩

/-- Scalar extension preserves horizontality in each direction. -/
theorem extend_intertwines {δ : Derivation k A A} {ε : Derivation k B B}
    (hc : ∀ a, ε (algebraMap A B a) = algebraMap A B (δ a))
    {M N : Type v} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    (C : Connection δ M) (D : Connection δ N) (f : M →ₗ[A] N)
    (hf : Function.Semiconj f C.op D.op) :
    Function.Semiconj (AlgebraTensorModule.lTensor B B f)
      (GLCAmitsurConnection.extend hc C).op (GLCAmitsurConnection.extend hc D).op := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m => simp only [extend_tmul, map_add, AlgebraTensorModule.lTensor_tmul, hf m]

variable (h)

/-- Extend both connections and supply the canonical coaction. -/
def extendObj (M : Base.{w,u,v} d) : Cover h where
  obj := ⟨B ⊗[A] M.carrier, canonical A B M.carrier⟩
  first := GLCAmitsurConnection.extend h.first M.first
  second := GLCAmitsurConnection.extend h.second M.second
  comm := (commutator_eq_zero_iff _ _).mp (extend_commutator_zero h.first h.second
    M.first M.second e.comm ((commutator_eq_zero_iff _ _).mpr M.comm))
  horizontal₁ := canonical_horizontal h.first M.first
  horizontal₂ := canonical_horizontal h.second M.second

def extendMap {M N : Base.{w,u,v} d} (f : BaseHom M N) :
    CoverHom (extendObj h M) (extendObj h N) :=
  ⟨⟨AlgebraTensorModule.lTensor B B f.hom, canonical_preserves A B f.hom⟩,
    extend_intertwines h.first M.first N.first f.hom f.first,
    extend_intertwines h.second M.second N.second f.hom f.second⟩

def scalarExtension : Base.{w,u,v} d ⥤ Cover h where
  obj := extendObj h
  map f := extendMap h f
  map_id _ := CoverHom.ext (GLCAmitsurModuleCategory.Hom.ext AlgebraTensorModule.lTensor_id)
  map_comp f g := CoverHom.ext (GLCAmitsurModuleCategory.Hom.ext
    (AlgebraTensorModule.lTensor_comp g.hom f.hom))

/-- Restriction to the equalizer preserves commutation without flatness. -/
def fixedObj (P : Cover h) : Base.{w,u,v} d where
  carrier := ↥(invariants A B P.obj.carrier P.obj.datum)
  first := descend h.first P.obj.datum P.first P.horizontal₁
  second := descend h.second P.obj.datum P.second P.horizontal₂
  comm := fun x => Subtype.ext (P.comm x.val)

def fixedMap {P Q : Cover h} (f : CoverHom P Q) : BaseHom (fixedObj h P) (fixedObj h Q) :=
  ⟨mapInvariants A B f.hom.hom f.hom.comm, fun x => Subtype.ext (f.first x.val),
    fun x => Subtype.ext (f.second x.val)⟩

def fixed : Cover h ⥤ Base.{w,u,v} d where
  obj := fixedObj h
  map f := fixedMap h f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Intertwining the operators in one direction also controls the inverse. -/
theorem symm_intertwines {R : Type u} [CommRing R]
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (i : M ≃ₗ[R] N) {f : M → M} {g : N → N} (p : Function.Semiconj i f g) :
    Function.Semiconj i.symm g f := by
  intro y
  apply i.injective
  rw [LinearEquiv.apply_symm_apply, p _, LinearEquiv.apply_symm_apply]

/-- An intertwining linear equivalence is an isomorphism of connection pairs. -/
def baseIso {M N : Base.{w,u,v} d} (i : M.carrier ≃ₗ[A] N.carrier)
    (p : Function.Semiconj i M.first.op N.first.op)
    (q : Function.Semiconj i M.second.op N.second.op) : M ≅ N where
  hom := ⟨i.toLinearMap, p, q⟩
  inv := ⟨i.symm.toLinearMap, symm_intertwines i p, symm_intertwines i q⟩
  hom_inv_id := BaseHom.ext (LinearMap.ext fun x => i.symm_apply_apply x)
  inv_hom_id := BaseHom.ext (LinearMap.ext fun x => i.apply_symm_apply x)

/-- The insertion of one and its inverse commute with both operators. -/
def unitAt [Module.FaithfullyFlat A B] (M : Base.{w,u,v} d) :
    M ≅ (fixed h).obj ((scalarExtension h).obj M) :=
  baseIso (M := M) (N := fixedObj h (extendObj h M)) (baseEquiv A B M.carrier)
    (fun x => (base_horizontal h.first M.first x).symm)
    (fun x => (base_horizontal h.second M.second x).symm)

def unitIso [Module.FaithfullyFlat A B] :
    𝟭 (Base.{w,u,v} d) ≅ scalarExtension h ⋙ fixed h :=
  NatIso.ofComponents (unitAt h) (by
    intro M N f
    exact BaseHom.ext (LinearMap.ext fun x => (baseEquiv_natural A B f.hom x).symm))

/-- Flat recovery and its inverse preserve the coaction and both operators. -/
def counitAt [Module.Flat A B] (P : Cover h) :
    (scalarExtension h).obj ((fixed h).obj P) ≅ P :=
  let i := recover A B P.obj.carrier P.obj.datum
  let Q := extendObj h (fixedObj h P)
  have hi : Preserves A B Q.obj.datum P.obj.datum i.toLinearMap :=
    recover_compatible A B P.obj.carrier P.obj.datum
  have p : Function.Semiconj i Q.first.op P.first.op :=
    recover_horizontal h.first P.obj.datum P.first P.horizontal₁
  have q : Function.Semiconj i Q.second.op P.second.op :=
    recover_horizontal h.second P.obj.datum P.second P.horizontal₂
  { hom := ⟨⟨i.toLinearMap, hi⟩, p, q⟩
    inv := ⟨⟨i.symm.toLinearMap,
      GLCAmitsurModuleCategory.preserves_symm (P := Q.obj) (Q := P.obj) i hi⟩,
      symm_intertwines i p, symm_intertwines i q⟩
    hom_inv_id := CoverHom.ext (GLCAmitsurModuleCategory.Hom.ext
      (LinearMap.ext fun x => i.symm_apply_apply x))
    inv_hom_id := CoverHom.ext (GLCAmitsurModuleCategory.Hom.ext
      (LinearMap.ext fun x => i.apply_symm_apply x)) }

def counitIso [Module.Flat A B] : fixed h ⋙ scalarExtension h ≅ 𝟭 (Cover h) :=
  NatIso.ofComponents (counitAt h) (by
    intro P Q f
    exact CoverHom.ext (GLCAmitsurModuleCategory.Hom.ext
      (LinearMap.ext (recover_natural A B f.hom.hom f.hom.comm))))

variable [Module.FaithfullyFlat A B]

/-- Faithfully flat descent with two specified commuting connections. -/
def equivalence : Base.{w,u,v} d ≌ Cover h where
  functor := scalarExtension h
  inverse := fixed h
  unitIso := unitIso h
  counitIso := counitIso h
  functor_unitIso_comp M := CoverHom.ext (GLCAmitsurModuleCategory.Hom.ext
    (LinearMap.ext (roundTrip A B M.carrier)))

/-- Horizontal maps correspond to horizontal, coaction-preserving maps. -/
def horizontalHomEquiv (M N : Base.{w,u,v} d) :
    BaseHom M N ≃ CoverHom (extendObj h M) (extendObj h N) :=
  (equivalence h).fullyFaithfulFunctor.homEquiv (X := M) (Y := N)

theorem horizontalHomEquiv_apply (M N : Base.{w,u,v} d) (f : BaseHom M N) :
    (horizontalHomEquiv h M N f).hom.hom = AlgebraTensorModule.lTensor B B f.hom := rfl

theorem horizontalHomEquiv_symm_apply (M N : Base.{w,u,v} d)
    (g : CoverHom (extendObj h M) (extendObj h N)) (x : M.carrier) :
    ((horizontalHomEquiv h M N).symm g).hom x =
      (baseEquiv A B N.carrier).symm
        (mapInvariants A B g.hom.hom g.hom.comm (baseEquiv A B M.carrier x)) := rfl

end
end GLCAmitsurHorizontalCategory
