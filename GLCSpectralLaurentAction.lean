import GLCSpectralLaurentTor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category HomologicalComplex
open scoped TensorProduct ZeroObject
namespace GLCSpectral.LaurentUnit.Derived
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 130000

namespace Change
set_option quotPrecheck false

section
variable {R : Type u} [CommRing R]
local notation "sh" => ComplexShape.down ℕ

/-- Read an endomorphism on the middle term of a zero-differential window. -/
theorem read_window (K : ChainComplex (ModuleCat.{u} R) ℕ) (g : K ⟶ K)
    (hf : K.d 2 1 = 0) (hg : K.d 1 0 = 0) :
    let e := K.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros (K.sc' 2 1 0) hf hg).homologyIso
    homologyMap g 1 ≫ e.hom = e.hom ≫ g.f 1 := by
  let t := (shortComplexFunctor' (ModuleCat.{u} R) sh 2 1 0).map g
  let i := K.homologyIsoSc' 2 1 0 (by simp) (by simp)
  have step : homologyMap g 1 ≫ i.hom = i.hom ≫ ShortComplex.homologyMap t := by
    let η := natIsoSc' (ModuleCat.{u} R) sh 2 1 0 (by simp) (by simp)
    change ShortComplex.homologyMap ((shortComplexFunctor (ModuleCat.{u} R) sh 1).map g) ≫
      ShortComplex.homologyMap (η.hom.app K) =
      ShortComplex.homologyMap (η.hom.app K) ≫ ShortComplex.homologyMap t
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    rw [η.hom.naturality]
  let j := (ShortComplex.LeftHomologyData.ofZeros (K.sc' 2 1 0) hf hg).homologyIso
  change homologyMap g 1 ≫ i.hom ≫ j.hom = (i.hom ≫ j.hom) ≫ g.f 1
  rw [← assoc,step,assoc,assoc]
  exact congrArg (i.hom ≫ ·) (ShortComplex.LeftHomologyMapData.homologyMap_comm t
    (ShortComplex.LeftHomologyMapData.ofZeros t hf hg hf hg))

theorem read (D : R →ₗ[R] R) (G : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [G.Additive]
    (h : G.map (ModuleCat.ofHom D) = 0)
    (g : End ((G.mapHomologicalComplex sh).obj (two D))) :
    homologyMap g 1 ≫ (H₁ D G h).hom = (H₁ D G h).hom ≫ g.f 1 := by
  apply read_window _ g

/-- Scalar restriction is on the target of a semilinear lift. -/
def twist (φ : R →+* R) (c : R) : ModuleCat.of R R ⟶
    (ModuleCat.restrictScalars φ).obj (ModuleCat.of R R) :=
  ModuleCat.semilinearMapAddEquiv φ (ModuleCat.of R R) (ModuleCat.of R R) {
    toFun := fun x => c * φ x
    map_add' := by intro x y; change c * φ (x+y) = c * φ x + c * φ y;rw [map_add,mul_add]
    map_smul' := by
      intro r x
      change c * φ (r*x) = φ r * (c * φ x)
      rw [map_mul,mul_left_comm] }


variable (φ : R →+* R)
local notation "U" => ModuleCat.of R R
local notation "res" => ModuleCat.restrictScalars φ

def value (u : U ⟶ (res).obj U) (r : R) : R := u r

theorem eval (u : U ⟶ (res).obj U) (r : R) :
    value φ u r = φ r * value φ u 1 := by
  let v := (ModuleCat.semilinearMapAddEquiv φ U U).symm u
  have h := v.map_smulₛₗ r (1 : R)
  change value φ u (r * 1) = φ r * value φ u 1 at h
  rwa [mul_one] at h

/-- A chain map to the restricted complex, with independent components. -/
def pair (D : R →ₗ[R] R) (u v : U ⟶ (res).obj U)
    (e : v ≫ (res).map (ModuleCat.ofHom D) = ModuleCat.ofHom D ≫ u) :
    two D ⟶ ((res).mapHomologicalComplex sh).obj (two D) where
  f
    | 0 => u
    | 1 => v
    | _ + 2 => 0
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    cases j with
    | zero =>
      rw [Functor.mapHomologicalComplex_obj_d, first]
      exact e
    | succ n =>
      rw [Functor.mapHomologicalComplex_obj_d, higher, Functor.map_zero, comp_zero, zero_comp]

/-- Endomorphisms of a tensor complex whose first differential has vanished. -/
def tensorPair (D : R →ₗ[R] R) (G : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [G.Additive]
    (h : G.map (ModuleCat.ofHom D) = 0) (u v : End (G.obj U)) :
    End ((G.mapHomologicalComplex sh).obj (two D)) where
  f
    | 0 => u
    | 1 => v
    | _ + 2 => 0
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    cases j with
    | zero => rw [Functor.mapHomologicalComplex_obj_d, first, h, comp_zero, zero_comp]
    | succ n =>
      rw [Functor.mapHomologicalComplex_obj_d, higher, Functor.map_zero, comp_zero, zero_comp]

end

variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k
local notation "U" => ModuleCat.of A A
local notation "K" => ModuleCat.of A k
local notation "G" => tensorBy (R := A) k
local notation "sh" => ComplexShape.down ℕ
local notation "P" => two (boundary k)
attribute [local instance 5] residue
attribute [local instance high] Semiring.toModule

variable (σ : LaurentPolynomial k →+* LaurentPolynomial k)

/-- The change on a single tensor term. Its balancing is certified by on_pure. -/
def applyTensor (u : U ⟶ (ModuleCat.restrictScalars σ).obj U) : (G).obj U ⟶ (G).obj U :=
  (G).map (ModuleCat.ofHom (LinearMap.mulLeft A (value σ u 1)))

theorem coord (a : k) (x : A) :
    (ρ_ K).hom (a ⊗ₜ[A] x) = atOne k x * a := rfl

theorem on_pure (h : ∀ r, atOne k (σ r) = atOne k r) (u : U ⟶ (ModuleCat.restrictScalars σ).obj U) (a : k) (x : A) :
    applyTensor k σ u (a ⊗ₜ[A] x) = a ⊗ₜ[A] value σ u x := by
  apply (ModuleCat.mono_iff_injective (ρ_ K).hom).mp (by infer_instance)
  change (ρ_ K).hom (a ⊗ₜ[A] (value σ u 1 * x)) = _
  rw [coord,coord, eval σ u x,map_mul,map_mul,h,mul_comm (atOne k x)]

/-- The actual tensor complex of the projective resolution at the unit. -/
abbrev tensored := ((G).mapHomologicalComplex sh).obj P

def inducedChain (g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P) :
    End (tensored k) :=
  tensorPair (boundary k) G (tensor_zero k)
    (applyTensor k σ (g.f 0)) (applyTensor k σ (g.f 1))

theorem pure_components (h : ∀ r, atOne k (σ r) = atOne k r)
    (g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P) (a : k) (x : A) :
    (inducedChain k σ g).f 0 (a ⊗ₜ[A] x) = a ⊗ₜ[A] value σ (g.f 0) x ∧
    (inducedChain k σ g).f 1 (a ⊗ₜ[A] x) = a ⊗ₜ[A] value σ (g.f 1) x :=
  ⟨on_pure k σ h _ a x, on_pure k σ h _ a x⟩

/-- The map on Mathlib Tor obtained by applying homology to the tensor comparison. -/
abbrev TorLine := ((Tor (ModuleCat.{u} A) 1).obj K).obj K

def torMap (g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P) :
    TorLine k ⟶ TorLine k :=
  let i := (atUnit k).isoLeftDerivedObj G 1
  i.hom ≫ homologyMap (inducedChain k σ g) 1 ≫ i.inv

/-- Transport only as far as the actual tensor term, before the right unitor. -/
def termIso : TorLine k ≅ (G).obj U :=
  (atUnit k).isoLeftDerivedObj G 1 ≪≫ H₁ (boundary k) G (tensor_zero k)

theorem term_square (g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P) :
    torMap k σ g ≫ (termIso k).hom =
      (termIso k).hom ≫ applyTensor k σ (g.f 1) := by
  simp only [torMap, termIso, Iso.trans_hom, assoc, Iso.inv_hom_id_assoc]
  rw [read (boundary k) G (tensor_zero k)]
  rfl

/-- The inverse image of a scalar under the previously checked Tor comparison. -/
def cls (a : k) : TorLine k := (torOne k).inv a

theorem to_term (a : k) : (termIso k).hom (cls k a) = a ⊗ₜ[A] (1 : A) := by
  change (termIso k).hom ((termIso k).inv ((ρ_ K).inv a)) = _
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
  rfl

theorem on_class (h : ∀ r, atOne k (σ r) = atOne k r)
    (g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P) (a : k) :
    torMap k σ g (cls k a) = cls k (atOne k (value σ (g.f 1) 1) * a) := by
  apply (ModuleCat.mono_iff_injective (torOne k).hom).mp (by infer_instance)
  change (ρ_ K).hom ((termIso k).hom (torMap k σ g (cls k a))) =
    (torOne k).hom ((torOne k).inv _)
  rw [← ModuleCat.comp_apply (torMap k σ g), term_square, ModuleCat.comp_apply, to_term,
      on_pure k σ h, coord, ← ModuleCat.comp_apply, Iso.inv_hom_id]
  rfl

/-- The two components of an arbitrary lift are constrained by the chain square. -/
theorem relation (g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P) :
    boundary k (value σ (g.f 1) 1) =
      σ (LaurentPolynomial.T 1 - 1) * value σ (g.f 0) 1 := by
  have e := g.comm 1 0
  rw [Functor.mapHomologicalComplex_obj_d,first] at e
  have w := congrArg (fun y => value σ y 1) e
  change boundary k (value σ (g.f 1) 1) = value σ (g.f 0) (boundary k 1) at w
  rw [w,eval,show boundary k 1 = LaurentPolynomial.T 1 - 1 from mul_one _]

variable (F : Lift k)
local notation "W" => ((ModuleCat.restrictScalars F.sub).mapHomologicalComplex sh).obj P

/-- The signed Laurent lift before taking the tensor product. -/
def explicitLift : P ⟶ W :=
  pair F.sub (boundary k) (twist F.sub 1) (twist F.sub F.factor) (by
    apply ConcreteCategory.hom_ext
    intro x
    change ((LaurentPolynomial.T 1 : A) - 1) * (F.factor * F.sub x) =
      1 * F.sub (((LaurentPolynomial.T 1 : A) - 1) * (show A from x))
    rw [one_mul, map_mul, F.relation, mul_assoc])

theorem lifts_id (r : A) :
    atOne k (value F.sub ((explicitLift k F).f 0) r) = atOne k r := by
  change atOne k (1 * F.sub r) = _
  rw [one_mul,F.preserves]

theorem lifted_odd (x : A) :
    value F.sub ((explicitLift k F).f 1) x =
      (liftOdd F.sub F.factor (TrivSqZeroExt.inr x)).snd := rfl

theorem factor (g : P ⟶ W) :
    value F.sub (g.f 1) 1 = F.factor * value F.sub (g.f 0) 1 := by
  apply regular k
  rw [relation,F.relation,mul_assoc]
  rfl

/-- Every augmentation-preserving substitution has a lift. -/
theorem exists_factor (h : ∀ r, atOne k (σ r) = atOne k r) :
    ∃ v : A, σ (LaurentPolynomial.T 1 - 1) = (LaurentPolynomial.T 1 - 1) * v := by
  have e : atOne k (σ (LaurentPolynomial.T 1 - 1)) = 0 := by rw [h]; simp
  obtain ⟨v,hv⟩ := (exact_unit k _).mp e
  exact ⟨v,hv.symm⟩

theorem exists_lift (h : ∀ r, atOne k (σ r) = atOne k r) :
    ∃ g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P,
      ∀ r : A, atOne k (value σ (g.f 0) r) = atOne k r := by
  obtain ⟨v,hv⟩ := exists_factor k σ h
  let f : Lift k := ⟨σ,v,h,hv⟩
  exact ⟨explicitLift k f, lifts_id k f⟩

/-- Change of rings on Tor via a lift of the identity on the residue module.
No factor or preferred lift is a parameter. -/
def changeTor (h : ∀ r, atOne k (σ r) = atOne k r) : TorLine k ⟶ TorLine k :=
  torMap k σ (exists_lift k σ h).choose

theorem any_lift (g : P ⟶ W) (e : ∀ r : A, atOne k (value F.sub (g.f 0) r) = atOne k r)
    (a : k) :
    torMap k F.sub g (cls k a) = cls k (atOne k F.factor * a) := by
  rw [on_class k F.sub F.preserves, factor k F g,map_mul,e,map_one,mul_one]

theorem acts (a : k) :
    changeTor k F.sub F.preserves (cls k a) = cls k (atOne k F.factor * a) :=
  any_lift k F _ (exists_lift k F.sub F.preserves).choose_spec a

/-- Any semilinear chain lift over the same substitution inducing the identity
on the augmentation gives this same morphism of Tor objects. -/
theorem independent (h : ∀ r, atOne k (σ r) = atOne k r)
    (g : P ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex sh).obj P)
    (e : ∀ r : A, atOne k (value σ (g.f 0) r) = atOne k r) :
    changeTor k σ h = torMap k σ g := by
  obtain ⟨v,hv⟩ := exists_factor k σ h
  let B : Lift k := ⟨σ,v,h,hv⟩
  apply (cancel_epi (torOne k).inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact (acts k B a).trans (any_lift k B g e a).symm

theorem explicit_agrees :
    changeTor k F.sub F.preserves = torMap k F.sub (explicitLift k F) :=
  independent k F.sub F.preserves _ (lifts_id k F)

theorem coordinate (a : k) : (torOne k).hom (cls k a) = a := by
  rw [cls,← ModuleCat.comp_apply, Iso.inv_hom_id]
  rfl

theorem cls_injective : Function.Injective (cls k) :=
  Function.LeftInverse.injective (coordinate k)

open DualNumber

/-- The old exterior coordinate, now read on actual Tor classes. -/
def symbol (x : TorLine k) : k[ε] := (show k from (torOne k).hom x) • (ε : k[ε])

theorem symbol_cls (a : k) : symbol k (cls k a) = a • (ε : k[ε]) := by
  rw [symbol,coordinate]

theorem symbol_action (x : TorLine k) :
    symbol k (changeTor k F.sub F.preserves x) = carried k F (symbol k x) := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (torOne k).inv).mp (by infer_instance) x
  change symbol k (changeTor k F.sub F.preserves (cls k a)) = carried k F (symbol k (cls k a))
  rw [acts, symbol_cls, symbol_cls]
  apply TrivSqZeroExt.ext <;> simp [carried, liftOdd_fst, liftOdd_snd]

theorem nonzero : cls k 1 ≠ 0 := by
  intro e
  have h := coordinate k 1
  rw [e,map_zero] at h
  exact zero_ne_one h

theorem signed :
    changeTor k (square k).sub (square k).preserves (cls k 1) = cls k 2 ∧
    changeTor k (inverse k).sub (inverse k).preserves (cls k 1) = cls k (-1) := by
  rw [acts,acts,mul_one,mul_one]
  simp [square,inverse,one_add_one_eq_two]

end Change
end
end GLCSpectral.LaurentUnit.Derived
