import Mathlib.FieldTheory.Galois.Basic
import GLCProjectiveOriginChange

/-!
## Finite Galois descent of horizontal lines

Use the adjunction unit on global sections to compute the semilinear
map at the origin. Comparing it with the affine tensor mate makes the
composition law independent of any choices of coordinates on fibers.
All arrows in the datum live in the actual horizontal sheaf category
of this two-chart model. The canonical datum uses the scheme pullback
comparison for each automorphism fixing the base.
-/

namespace GLCProjectiveGlobal.Origin.GaloisLine
open CategoryTheory AlgebraicGeometry Opposite Polynomial
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
open GLC1.ProjectiveLine TwoChart Equalizer Cohomology
open Cartier.FieldChange (coefficients chart_coefficients)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 130000
set_option quotPrecheck false
variable {k K L : Type u} [Field k] [Field K] [Field L] [CharZero k] [CharZero K] [CharZero L]
open Change
open GLCAffinePullbackTower ModuleCat

section
variable (φ : k →+* K) (ψ : K →+* L) {ρ : k →+* L}

omit [CharZero k] [CharZero K] [CharZero L] in
theorem composite (w : ψ.comp φ = ρ) :
    coefficients K ψ ≫ coefficients k φ = coefficients k ρ := by
  subst ρ
  apply (cover L).hom_ext
  intro i
  rw [cover_map, ← Category.assoc, chart_coefficients, Category.assoc,
    chart_coefficients, chart_coefficients, ← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun f => Spec.map f ≫ chartMap k i)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact map_map (p := p) φ ψ

/-- Horizontal lift of the ordinary scheme pullback comparison. -/
def successive (w : ψ.comp φ = ρ) (A : Bundle k) :
    (Change.extend ψ).obj ((Change.extend φ).obj A) ≅ (Change.extend ρ).obj A :=
  (fullyFaithful L).preimageIso ((pullAlong (composite φ ψ w)).app A.source)

theorem successive_base (w : ψ.comp φ = ρ) (A : Bundle k) :
    (successive φ ψ w A).hom.base = (pullAlong (composite φ ψ w)).hom.app A.source :=
  (fullyFaithful L).map_preimage _

def composeIso (w : ψ.comp φ = ρ) :
    Change.extend φ ⋙ Change.extend ψ ≅ Change.extend ρ :=
  NatIso.ofComponents (successive φ ψ w) (by
    intro A B f
    apply arrow_ext
    change ((Change.extend ψ).map ((Change.extend φ).map f)).base ≫
        (successive φ ψ w B).hom.base = (successive φ ψ w A).hom.base ≫ _
    rw [successive_base, successive_base, extend_map, extend_map, extend_map]
    exact (pullAlong (composite φ ψ w)).hom.naturality f.base)

end

section
variable {X Y Z : Scheme.{u}}
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)
private theorem onTop {M N : X.Modules} {a b : M ⟶ N} (w : a = b) (x : Sec M ⊤) :
    a.val.app (op ⊤) x = b.val.app (op ⊤) x := by rw [w]

def seed (f : Y ⟶ X) (M : X.Modules) (x : Sec M ⊤) : Sec ((pull f).obj M) ⊤ :=
  ((schemeAdj f).unit.app M).val.app (op ⊤) x

theorem seed_map (f : Y ⟶ X) {M N : X.Modules} (a : M ⟶ N) (x : Sec M ⊤) :
    ((pull f).map a).val.app (op ⊤) (seed f M x) = seed f N (a.val.app (op ⊤) x) :=
  onTop ((schemeAdj f).unit.naturality a).symm x

theorem seed_unit (f : Y ⟶ X) (r : Γ(X,⊤)) :
    (pullUnitIso f).hom.val.app (op ⊤) (seed f (𝒪 X) r) = f.appTop r :=
  (onTop (pullUnitIso_transpose f) r).trans (toPushUnit_app f ⊤ r)

end

section
variable {X Y Z : Scheme.{u}}
theorem seed_comp {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} (w : g ≫ f = h)
    (M : X.Modules) (x : Sec M ⊤) :
    ((pullAlong w).hom.app M).val.app (op ⊤) (seed g ((pull f).obj M) (seed f M x)) = seed h M x := by
  subst h
  have a := pullCompIso_homEquiv g f (N := M) (𝟙 ((pull (g ≫ f)).obj M))
  rw [Category.comp_id, Adjunction.comp_homEquiv, (schemeAdj (g ≫ f)).homEquiv_unit _ _ (𝟙 _),
    (push (g ≫ f)).map_id] at a
  exact onTop a x

end

section
variable {X Y Z W : Scheme.{u}}
private theorem cross {P Q R : W.Modules} (a : P ≅ R) (b : Q ≅ R)
    (x : Sec P ⊤) (y : Sec Q ⊤)
    (h : a.hom.val.app (op ⊤) x = b.hom.val.app (op ⊤) y) :
    (a ≪≫ b.symm).hom.val.app (op ⊤) x = y := by
  exact (congrArg (b.inv.val.app (op ⊤)) h).trans (iso_cancel b ⊤ y)
theorem seed_turn {f : Y ⟶ X} {j : W ⟶ Y} {i : Z ⟶ X} {q : W ⟶ Z}
    (w : j ≫ f = q ≫ i) (M : X.Modules) (x : Sec M ⊤) :
    ((GLCAffineCechBaseChange.turn w).hom.app M).val.app (op ⊤) (seed j ((pull f).obj M) (seed f M x)) =
      seed q ((pull i).obj M) (seed i M x) := by
  exact cross ((pullAlong w).app M) ((pullAlong (show q ≫ i = q ≫ i from rfl)).app M)
    (seed j ((pull f).obj M) (seed f M x)) (seed q ((pull i).obj M) (seed i M x))
    ((seed_comp w M x).trans (seed_comp (show q ≫ i = q ≫ i from rfl) M x).symm)

end

section
local notation "p₀" => RigidLine.point k
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)
omit [CharZero k] in
theorem seed_one :
    seed p₀ (𝒪 (model k)) (1 : Γ(model k,⊤)) = unitFiber.hom (1 : k) := by
  let e := pullUnitIso p₀
  have h := seed_unit p₀ 1
  rw [map_one] at h
  change _ = e.inv.val.app (op ⊤) ((Scheme.ΓSpecIso (.of k)).inv 1)
  rw [map_one, ← h]
  exact (iso_cancel e ⊤ _).symm

omit [CharZero k] in
theorem value_seed (A : Bundle k) (s : Sec A.source ⊤) :
    value A s = seed p₀ A.source s := by
  let e := A.source.unitHomEquiv.trans (sectionsTop A.source)
  let v := e.symm s
  change ((pull p₀).map v).val.app (op ⊤) (unitFiber.hom (1 : k)) = _
  rw [← seed_one, seed_map]
  exact congrArg (seed p₀ A.source) (e.apply_symm_apply s)
open GLCAffineTildeHomUnique GLCAffineTildeHomEquiv GLCAffineTildeBaseChangeMap
open GLCAffinePullbackHom GLCAffinePullbackNatural GLCAffineCokernel
open scoped TensorProduct
variable [Algebra k K]
local notation "ι₀" => algebraMap k K
local notation "σ₀" => Spec.map (CommRingCat.ofHom ι₀)

private theorem eval_num (A : Bundle k) (x : (fiber k).obj A) :
    ((evaluateFiber k).inv.app A).val.app (op ⊤) x = numerator ((fiber k).obj A) ⊤ x := by
  let M := (pull (RigidLine.point k)).obj A.source
  have h : ((evaluateFiber k).hom.app A).val.app (op ⊤) (numerator ((fiber k).obj A) ⊤ x) = x :=
    ConcreteCategory.congr_hom ((homEquiv _ M).apply_symm_apply (𝟙 _)) x
  exact (congrArg (((evaluateFiber k).inv.app A).val.app (op ⊤)) h.symm).trans
    (iso_cancel ((evaluateFiber k).app A) ⊤ _)

omit [CharZero k] [CharZero K] in
private theorem tensor_seed (M : ModuleCat.{u} k) (x : M) :
    (pullToTensor (S := K) M).val.app (op ⊤)
      (seed σ₀ (tilde M) (numerator M ⊤ x)) =
    numerator ((tensorFunctor k K).obj M) ⊤ ((1 : K) ⊗ₜ[k] x) :=
  (onTop (pullToTensor_transpose (S := K) M) (numerator M ⊤ x)).trans
    (toPush_numerator (S := K) M x)

end

section
variable (φ : k →+* K)

def send (A : Bundle k) (x : (fiber k).obj A) : (fiber K).obj ((Change.extend φ).obj A) :=
  value ((Change.extend φ).obj A) (seed (coefficients k φ) A.source
    ((Equiv.ofBijective (value A) (value_bijective A)).symm x))

theorem send_value (A : Bundle k) (s : Sec A.source ⊤) :
    send φ A (value A s) =
      value ((Change.extend φ).obj A) (seed (coefficients k φ) A.source s) := by
  let e := Equiv.ofBijective (value A) (value_bijective A)
  unfold send
  change value ((Change.extend φ).obj A) (seed (coefficients k φ) A.source (e.symm (e s))) = _
  rw [Equiv.symm_apply_apply]

theorem send_natural {A B : Bundle k} (a : A ⟶ B) (x : (fiber k).obj A) :
    (fiber K).map ((Change.extend φ).map a) (send φ A x) = send φ B ((fiber k).map a x) := by
  obtain ⟨x,rfl⟩ := (value_bijective A).2 x
  rw [send_value, value_map, value_map, send_value, extend_map]
  exact congrArg (value ((Change.extend φ).obj B)) (seed_map (coefficients k φ) a.base x)


open GLCAffineCokernel
local notation "π₀" => coefficients k φ
theorem send_one : send φ (trivial k) (unitFiber.hom (1 : k)) = (unitCoordinate φ).hom 1 := by
  have h : value (trivial k) (1 : Γ(model k,⊤)) = unitFiber.hom (1 : k) :=
    (value_seed _ _).trans seed_one
  rw [← h, send_value, value_seed]
  change _ = ((pull (RigidLine.point K)).map (pullUnitIso π₀).inv).val.app (op ⊤) (unitFiber.hom (1 : K))
  rw [← seed_one, seed_map]
  have e := seed_unit π₀ 1
  rw [map_one] at e
  exact congrArg (seed (RigidLine.point K) ((Change.extend φ).obj (trivial k)).source)
    (by rw [← e]; exact (iso_cancel (pullUnitIso π₀) ⊤ _).symm)

end

section
variable (φ : k →+* K)
theorem send_comp (ψ : K →+* L) {ρ : k →+* L} (w : ψ.comp φ = ρ)
    (A : Bundle k) (x : (fiber k).obj A) :
    (fiber L).map (successive φ ψ w A).hom (send ψ ((Change.extend φ).obj A) (send φ A x)) = send ρ A x := by
  obtain ⟨x,rfl⟩ := (value_bijective A).2 x
  rw [send_value, send_value, value_map, send_value, successive_base]
  exact congrArg (value ((Change.extend ρ).obj A)) (seed_comp (composite φ ψ w) A.source x)

end

section
open GLCAffineTildeHomUnique GLCAffineTildeBaseChangeMap GLCAffinePullbackNatural
open scoped TensorProduct
local notation "ι₀" => algebraMap k K
local notation "σ₀" => Spec.map (CommRingCat.ofHom ι₀)

/-- The origin comparison carries this map to the unit tensor. -/
theorem send_tensor [Algebra k K] (A : Bundle k) (x : (fiber k).obj A) :
    (fiberComparison (k := k) (K := K)).hom.app A (send ι₀ A x) = (1 : K) ⊗ₜ[k] x := by
  let M := (fiber k).obj A
  let N := (tensorFunctor k K).obj M
  let e := (numeratorIso K).app N
  let t := (GLCAffineCechBaseChange.turn (point_square ι₀)).hom.app A.source
  let v := (evaluateFiber k).inv.app A
  have h : t.val.app (op ⊤) (send ι₀ A x) =
      seed σ₀ ((pull (RigidLine.point k)).obj A.source) x := by
    obtain ⟨s,rfl⟩ := (value_bijective A).2 x
    rw [send_value, value_seed, value_seed]
    exact seed_turn (point_square ι₀) A.source s
  have a : ((pull σ₀).map v).val.app (op ⊤) (t.val.app (op ⊤) (send ι₀ A x)) =
      seed σ₀ (tilde M) (numerator M ⊤ x) :=
    (congrArg (((pull σ₀).map v).val.app (op ⊤)) h).trans
      ((seed_map σ₀ v x).trans (congrArg (seed σ₀ (tilde M)) (eval_num A x)))
  have b := (congrArg ((pullToTensor (S := K) M).val.app (op ⊤)) a).trans
    (tensor_seed (K := K) M x)
  let P := pull (RigidLine.point K)
  let R := (pull (coefficients k ι₀)).obj A.source
  let y := send ι₀ A x
  change e.inv ((pullToTensor (S := K) M).val.app (op ⊤)
    (((pull σ₀).map v).val.app (op ⊤) (t.val.app (op ⊤)
      ((P.map (𝟙 R)).val.app (op ⊤) y)))) = _
  rw [P.map_id]
  exact (congrArg e.inv b).trans (ConcreteCategory.congr_hom e.hom_inv_id ((1 : K) ⊗ₜ[k] x))

end

section
abbrev V (A : Bundle K) := (fiber K).obj A

theorem exists_vector (A : Bundle K) : ∃ x : V A, x ≠ 0 := by
  have h : 0 < Module.finrank K (V A) := by rw [V, fiber_rank]; decide
  letI := Module.finite_of_finrank_pos h
  letI := Module.nontrivial_of_finrank_pos h
  exact exists_ne 0

theorem multiples {A : Bundle K} {x : V A} (hx : x ≠ 0) (y : V A) :
    ∃ c : K, c • x = y :=
  (finrank_eq_one_iff_of_nonzero' x hx).mp (fiber_rank A) y

theorem determined {A B : Bundle K} {x : V A} (hx : x ≠ 0) {f g : A ⟶ B}
    (h : (fiber K).map f x = (fiber K).map g x) : f = g := by
  apply (fiber_bijective A B).1
  apply ConcreteCategory.hom_ext
  intro y
  obtain ⟨c,rfl⟩ := multiples hx y
  exact (((fiber K).map f).hom.map_smul c x).trans ((congrArg (c • ·) h).trans
    (((fiber K).map g).hom.map_smul c x).symm)

private def coord {A : Bundle K} {x : V A} (hx : x ≠ 0) : K ≃ₗ[K] V A :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K (V A) x)
    ⟨fun _ _ h => smul_left_injective K hx h, multiples hx⟩

def readFiber (K : Type u) [Field K] [CharZero K] : (fiber K).FullyFaithful where
  preimage {A B} f := ((fiber_bijective A B).2 f).choose
  map_preimage {A B} f := ((fiber_bijective A B).2 f).choose_spec
  preimage_map {A B} f := (fiber_bijective A B).1 (((fiber_bijective A B).2 ((fiber K).map f)).choose_spec)

theorem lift_vector {A B : Bundle K} {x : V A} {y : V B} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : A ≅ B, (fiber K).map e.hom x = y := by
  let v := ((coord hx).symm.trans (coord hy)).toModuleIso
  refine ⟨(readFiber K).preimageIso v, ?_⟩
  change (fiber K).map ((readFiber K).preimage v.hom) x = y
  rw [CategoryTheory.Functor.FullyFaithful.map_preimage]
  have h : (coord hx) 1 = x := one_smul K x
  change coord hy ((coord hx).symm x) = y
  rw [(coord hx).symm_apply_eq.mpr h.symm]
  exact one_smul K y

end

section
open scoped TensorProduct
local notation "ι₀" => algebraMap k K
def transport (φ : k →+* K) (A : Bundle k) :
    (fiber k).obj A →ₛₗ[φ] (fiber K).obj ((Change.extend φ).obj A) where
  toFun := send φ A
  map_add' x y := by
    letI : Algebra k K := φ.toAlgebra
    change send ι₀ A (x+y) = send ι₀ A x + send ι₀ A y
    apply (ConcreteCategory.bijective_of_isIso ((fiberComparison (K := K)).hom.app A)).1
    rw [map_add,send_tensor,send_tensor,send_tensor,TensorProduct.tmul_add]
  map_smul' c x := by
    letI : Algebra k K := φ.toAlgebra
    change send ι₀ A (c • x) = ι₀ c • send ι₀ A x
    apply (ConcreteCategory.bijective_of_isIso ((fiberComparison (K := K)).hom.app A)).1
    rw [map_smul,send_tensor,send_tensor, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]

theorem send_ne (φ : k →+* K) {A : Bundle k} {x : V A} (h : x ≠ 0) :
    send φ A x ≠ 0 := by
  have nonzero : (unitFiber (k := k)).hom (1 : k) ≠ 0 :=
    (unitFiber (k := k)).toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero
  obtain ⟨e,he⟩ := lift_vector (A := trivial k) nonzero h
  rw [← he, ← send_natural, send_one]
  exact ((fiber K).mapIso ((Change.extend φ).mapIso e)).toLinearEquiv.map_ne_zero_iff.mpr
    ((unitCoordinate φ).toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero)

end

section
variable [Algebra k K]
local notation "G" => K ≃ₐ[k] K

def auto (g : G) : K →+* K := g.toAlgHom.toRingHom

omit [CharZero k] [CharZero K] in
theorem fixed_base (g : G) : (auto g).comp (algebraMap k K) = algebraMap k K :=
  RingHom.ext g.commutes

/-- Galois descent on horizontal sheaves. The pullbacks compose by
the geometric comparison, never by an object equality. -/
structure Datum (k : Type u) [Field k] [Algebra k K] (A : Bundle K) where
  arrow : ∀ g : K ≃ₐ[k] K, (Change.extend (auto g)).obj A ≅ A
  cocycle : ∀ g h : K ≃ₐ[k] K, (Change.extend (auto g)).mapIso (arrow h) ≪≫ arrow g =
    successive (auto h) (auto g) (ρ := auto (g*h)) rfl A ≪≫ arrow (g*h)

variable {A : Bundle K}
def act (D : Datum k A) (g : G) (x : V A) : V A :=
  (fiber K).map (D.arrow g).hom (send (auto g) A x)

omit [CharZero k] in
theorem act_mul (D : Datum k A) (g h : G) (x : V A) :
    act D (g*h) x = act D g (act D h x) := by
  let y := send (auto g) ((Change.extend (auto h)).obj A) (send (auto h) A x)
  have e := congrArg (fun i => (fiber K).map i.hom y) (D.cocycle g h)
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, (fiber K).map_comp,
    ModuleCat.comp_apply] at e
  unfold y at e
  rw [send_natural, send_comp] at e
  exact e.symm

end

section
variable [Algebra k K] [FiniteDimensional k K]
local notation "G" => K ≃ₐ[k] K

/- Independence of automorphisms makes some twisted trace nonzero. -/
omit [CharZero k] [CharZero K] in
theorem trace_ne_zero (c : G → K) (hc : c 1 ≠ 0) :
    ∃ t : K, ∑ g : G, g t * c g ≠ 0 := by
  classical
  have lin : LinearIndependent K (fun g : G => (g : K → K)) :=
    LinearIndependent.comp (ι' := G) (linearIndependent_monoidHom K K) (fun g => g) (fun x y h => by
      ext t
      exact DFunLike.ext_iff.1 h t)
  by_contra! h
  apply hc
  apply Fintype.linearIndependent_iff.mp lin c _ 1
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [mul_comm] using h t

end

section
variable [Algebra k K] {A : Bundle K}
local notation "G" => K ≃ₐ[k] K
omit [CharZero k]

def action (D : Datum k A) (g : G) : V A →ₛₗ[auto g] V A where
  toFun := act D g
  map_add' x y := by
    unfold act
    rw [show send (auto g) A (x+y) = _ from map_add (transport (auto g) A) x y]
    exact ((fiber K).map (D.arrow g).hom).hom.map_add _ _
  map_smul' c x := by
    unfold act
    rw [show send (auto g) A (c • x) = _ from (transport (auto g) A).map_smulₛₗ c x]
    exact ((fiber K).map (D.arrow g).hom).hom.map_smul _ _

theorem act_ne (D : Datum k A) (g : G) {x : V A} (hx : x ≠ 0) : act D g x ≠ 0 :=
  ((fiber K).mapIso (D.arrow g)).toLinearEquiv.map_ne_zero_iff.mpr (send_ne (auto g) hx)

theorem act_one (D : Datum k A) (x : V A) : act D 1 x = x := by
  have h : Function.Injective (action D 1) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    exact by_contra fun hn => act_ne D 1 hn hz
  apply h
  exact (act_mul D 1 1 x).symm.trans (congrArg (fun g => act D g x) (one_mul 1))

theorem invariant [FiniteDimensional k K] (D : Datum k A) :
    ∃ y : V A, y ≠ 0 ∧ ∀ g : G, act D g y = y := by
  classical
  obtain ⟨x,hx⟩ := exists_vector A
  choose c hc using fun g : G => multiples hx (act D g x)
  have h : c 1 ≠ 0 := by
    intro h
    exact act_ne D 1 hx ((hc 1).symm.trans (by rw [h, zero_smul]))
  obtain ⟨t,ht⟩ := trace_ne_zero c h
  let f := fun g : G => act D g (t • x)
  refine ⟨∑ g, f g, ?_, fun g => ?_⟩
  · have e : ∑ g, f g = (∑ g : G, g t * c g) • x := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro g _
      rw [mul_smul, hc]
      exact (action D g).map_smulₛₗ t x
    rw [e]
    exact smul_ne_zero ht hx
  · change action D g (∑ i, f i) = _
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i _ => (act_mul D g i (t • x)).symm)).trans
      (Equiv.sum_comp (Equiv.mulLeft g) f)

end

section
variable [Algebra k K] {A : Bundle K}
local notation "G" => K ≃ₐ[k] K

def fromFrame (a : ∀ g : G, (Change.extend (auto g)).obj A ≅ A)
    (x : V A) (hx : x ≠ 0)
    (fixes : ∀ g : G, (fiber K).map (a g).hom (send (auto g) A x) = x) :
    Datum k A where
  arrow := a
  cocycle g h := by
    apply Iso.ext
    apply determined (send_ne (auto g) (send_ne (auto h) hx))
    simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, (fiber K).map_comp,
      ModuleCat.comp_apply]
    rw [send_natural, fixes, fixes, send_comp, fixes]

omit [CharZero k] in
theorem prescribed (k : Type u) [Field k] [Algebra k K] {x : V A} (hx : x ≠ 0) :
    ∃ D : Datum k A, ∀ g : K ≃ₐ[k] K, act D g x = x := by
  choose a ha using fun g : K ≃ₐ[k] K => lift_vector (send_ne (auto g) hx) hx
  exact ⟨fromFrame a x hx ha, ha⟩

/-- The canonical action on an actual extended line. -/
def canonical (K : Type u) [Field K] [CharZero K] [Algebra k K] (B : Bundle k) :
    Datum k ((Change.extend (algebraMap k K)).obj B) :=
  let x := (exists_vector B).choose
  fromFrame (fun g => successive _ (auto g) (fixed_base g) B)
    (send (algebraMap k K) B x) (send_ne _ (exists_vector B).choose_spec)
    (fun g => send_comp _ (auto g) (fixed_base g) B x)

theorem canonical_act (B : Bundle k) (g : G) (x : V B) :
    act (canonical K B) g (send (algebraMap k K) B x) = send (algebraMap k K) B x :=
  send_comp _ (auto g) (fixed_base g) B x

end

section
variable [Algebra k K] {A B : Bundle K}
local notation "G" => K ≃ₐ[k] K

def Compatible (D : Datum k A) (E : Datum k B) (f : A ⟶ B) : Prop :=
  ∀ g : G, (Change.extend (auto g)).map f ≫ (E.arrow g).hom = (D.arrow g).hom ≫ f

omit [CharZero k] in
theorem compatible_iff (D : Datum k A) (E : Datum k B) (f : A ⟶ B) :
    Compatible D E f ↔ ∀ (g : G) (x : V A),
      act E g ((fiber K).map f x) = (fiber K).map f (act D g x) := by
  constructor
  · intro h g x
    have w := ConcreteCategory.congr_hom (congrArg (fiber K).map (h g)) (send (auto g) A x)
    simp only [(fiber K).map_comp, ModuleCat.comp_apply] at w
    change (fiber K).map (E.arrow g).hom ((fiber K).map ((Change.extend (auto g)).map f)
      (send (auto g) A x)) = (fiber K).map f (act D g x) at w
    rw [send_natural] at w
    exact w
  · intro h g
    obtain ⟨x,hx⟩ := exists_vector A
    apply determined (send_ne (auto g) hx)
    rw [(fiber K).map_comp,(fiber K).map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,
      send_natural]
    exact h g x

/-- Every descent datum comes from any chosen base line up to a compatible isomorphism. -/
theorem effective [FiniteDimensional k K] (D : Datum k A) (B : Bundle k) :
    ∃ e : (Change.extend (algebraMap k K)).obj B ≅ A,
      Compatible (canonical K B) D e.hom := by
  obtain ⟨y,hy,fixes⟩ := invariant D
  obtain ⟨b,hb⟩ := exists_vector B
  obtain ⟨e,he⟩ := lift_vector (send_ne (algebraMap k K) hb) hy
  refine ⟨e, fun g => ?_⟩
  apply determined (send_ne (auto g) (send_ne (algebraMap k K) hb))
  rw [(fiber K).map_comp,(fiber K).map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,
    send_natural,he]
  change act D g y = (fiber K).map e.hom (act (canonical K B) g _)
  rw [canonical_act,he,fixes]

end

section
variable [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
local notation "G" => K ≃ₐ[k] K
local notation "ι₀" => algebraMap k K
local notation "P" => Change.extend ι₀

omit [CharZero k] [CharZero K] in
private theorem descend_scalar (a : K) (h : ∀ g : G, g a = a) :
    ∃ b : k, ι₀ b = a := by
  change a ∈ Set.range (algebraMap k K)
  rw [← IntermediateField.mem_bot]
  rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField k K)]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr fun g _ => h g

theorem fixed_iff (A : Bundle k) (y : V ((P).obj A)) :
    (∀ g : G, act (canonical K A) g y = y) ↔ ∃ x : V A, send ι₀ A x = y := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_vector A
    obtain ⟨a,rfl⟩ := multiples (send_ne ι₀ hx) y
    have ha : ∀ g : G, g a = a := by
      intro g
      apply smul_left_injective K (send_ne ι₀ hx)
      have e := (action (canonical K A) g).map_smulₛₗ a (send ι₀ A x)
      change act (canonical K A) g (a • send ι₀ A x) = g a • act (canonical K A) g (send ι₀ A x) at e
      rw [canonical_act, h] at e
      exact e.symm
    obtain ⟨b,rfl⟩ := descend_scalar a ha
    exact ⟨b • x, (transport ι₀ A).map_smulₛₗ b x⟩
  · rintro ⟨x,rfl⟩ g
    exact canonical_act A g x

/-- The morphism equalizer for canonical descent data, including noninvertible maps. -/
theorem descend_hom {A B : Bundle k} (f : (P).obj A ⟶ (P).obj B) :
    Compatible (canonical K A) (canonical K B) f ↔ ∃! u : A ⟶ B, (P).map u = f := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_vector A
    obtain ⟨y,hy⟩ := (fixed_iff B ((fiber K).map f (send ι₀ A x))).mp (by
      intro g
      rw [(compatible_iff _ _ _).mp h,canonical_act])
    let m := (LinearMap.toSpanSingleton k (V B) y).comp (coord hx).symm.toLinearMap
    obtain ⟨u,hu⟩ := (fiber_bijective A B).2 (ModuleCat.ofHom (X := V A) (Y := V B) m)
    have e : (fiber k).map u x = y := by
      change (fiber k).map u = _ at hu
      rw [hu]
      change (coord hx).symm x • y = y
      rw [(coord hx).symm_apply_eq.mpr (show x = coord hx 1 from (one_smul k x).symm), one_smul]
    have eu : (P).map u = f := by
      apply determined (send_ne ι₀ hx)
      rw [send_natural,e,hy]
    refine ⟨u,eu,fun v hv => ?_⟩
    apply determined hx
    have inj : Function.Injective (transport ι₀ B) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      exact by_contra fun hn => send_ne ι₀ hn hz
    apply inj
    change send ι₀ B _ = send ι₀ B _
    rw [← send_natural, ← send_natural,hv,eu]
  · rintro ⟨u,rfl,_⟩ g
    exact ((composeIso ι₀ (auto g) (fixed_base g)).hom.naturality u)

end

section
variable [Algebra k K]

/- Twist the invariant frame by an anti-invariant scalar. The sign
is visible on a horizontal sheaf descent datum in the original frame. -/
omit [CharZero k] in
theorem signed {A : Bundle K} {x : V A} (hx : x ≠ 0)
    (g : K ≃ₐ[k] K) {t : K} (ht : t ≠ 0) (move : g t = -t) :
    ∃ D : Datum k A, (∀ h : K ≃ₐ[k] K, act D h (t • x) = t • x) ∧
      ∀ c : K, act D g (c • x) = (-g c) • x := by
  obtain ⟨D,h⟩ := prescribed k (smul_ne_zero ht hx)
  refine ⟨D,h,fun c => ?_⟩
  have e : act D g x = -x := by
    apply smul_right_injective (V A) (neg_ne_zero.mpr ht)
    have r := (action D g).map_smulₛₗ t x
    change act D g _ = g t • act D g x at r
    rw [move, h] at r
    change -t • act D g x = -t • (-x)
    rw [← r, neg_smul, smul_neg, neg_neg]
  have q := (action D g).map_smulₛₗ c x
  change act D g _ = g c • act D g x at q
  rw [q,e,neg_smul,smul_neg]

end

end
end GLCProjectiveGlobal.Origin.GaloisLine
