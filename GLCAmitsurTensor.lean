import GLCFixedRankDescent
import GLCAffinePairing

/-!
# Tensor products of supplied Amitsur coactions

The coefficient factors multiply in B, and the module factors map to
the tensor product over B. Flat recovery supplies generators on which
the coaction laws can be checked. Under faithful flatness, the tensor
of the two invariant modules is the invariant module of this coaction.
-/

open TensorProduct
open GLCAmitsurModuleCategory (Coact Hom)
open GLCAmitsurCoaction (invariants Datum)
open GLCAmitsurEffective (recover canonical)
open GLCAmitsurRoundTrip
open GLCAffinePairing (tensorCompare)

namespace GLCAmitsurTensor
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  (P Q : Coact A B)

abbrev Inv := ↥(invariants A B P.carrier P.datum)

local notation "T" => (P.carrier ⊗[B] Q.carrier)

/-- Multiply the coefficients of the two supplied coactions, then
impose the balancing relations for the B-module tensor product. -/
def rho : T →ₗ[B] B ⊗[A] T :=
  (AlgebraTensorModule.lTensor B B (mapOfCompatibleSMul B A P.carrier Q.carrier)).comp
    ((tensorCompare A B P.carrier Q.carrier).toLinearMap.comp
      (TensorProduct.map P.datum.rho Q.datum.rho))

theorem rho_tmul (p : P.carrier) (q : Q.carrier) :
    rho P Q (p ⊗ₜ[B] q) =
      AlgebraTensorModule.lTensor B B (mapOfCompatibleSMul B A P.carrier Q.carrier)
        (tensorCompare A B P.carrier Q.carrier (P.datum.rho p ⊗ₜ[B] Q.datum.rho q)) := rfl

theorem rho_invariant (p : Inv P) (q : Inv Q) :
    rho P Q (p.val ⊗ₜ[B] q.val) = 1 ⊗ₜ[A] (p.val ⊗ₜ[B] q.val) := by
  have hp : P.datum.rho p.val = 1 ⊗ₜ[A] p.val := p.property
  have hq : Q.datum.rho q.val = 1 ⊗ₜ[A] q.val := q.property
  rw [rho_tmul, hp, hq, GLCAffinePairing.tensorCompare_tmul, one_mul]
  rfl

section Flat
variable [Module.Flat A B]

/-- Recover the two factors separately after distributing scalar extension. -/
def recoverTensor : B ⊗[A] (Inv P ⊗[A] Inv Q) ≃ₗ[B] T :=
  (tensorCompare A B (Inv P) (Inv Q)).symm.trans
    (TensorProduct.congr (recover A B P.carrier P.datum) (recover A B Q.carrier Q.datum))

theorem recoverTensor_tmul (b : B) (p : Inv P) (q : Inv Q) :
    recoverTensor P Q (b ⊗ₜ[A] (p ⊗ₜ[A] q)) = b • (p.val ⊗ₜ[B] q.val) := by
  simp only [recoverTensor, LinearEquiv.trans_apply, GLCAffinePairing.tensorCompare_symm_tmul,
    TensorProduct.congr_tmul, GLCAmitsurEffective.recover_tmul, one_smul, TensorProduct.smul_tmul']

private theorem generate (S : T → Prop) (hz : S 0)
    (ha : ∀ x y, S x → S y → S (x + y))
    (hs : ∀ (b : B) x, S x → S (b • x))
    (ht : ∀ (p : Inv P) (q : Inv Q), S (p.val ⊗ₜ[B] q.val)) (x : T) : S x := by
  obtain ⟨z, rfl⟩ := (recoverTensor P Q).surjective x
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul b w =>
    induction w using TensorProduct.induction_on with
    | zero => rwa [tmul_zero, map_zero]
    | add x y hx hy => rw [tmul_add, map_add]; exact ha _ _ hx hy
    | tmul p q => rw [recoverTensor_tmul]; exact hs _ _ (ht p q)

/-- The actual tensor coaction on the tensor product over B. -/
def tensor : Coact A B where
  carrier := T
  datum := {
    rho := rho P Q
    counit_rho := by
      refine generate P Q _ (by simp) ?_ ?_ ?_
      · intro x y hx hy
        rw [map_add, map_add, hx, hy]
      · intro b x hx
        rw [map_smul, map_smul, hx]
      · intro p q
        rw [rho_invariant, GLCAmitsurCoaction.counit_tmul, one_smul]
    coassoc := by
      refine generate P Q _ (by simp) ?_ ?_ ?_
      · intro x y hx hy
        simp only [map_add, hx, hy]
      · intro b x hx
        simp only [map_smul, hx]
      · intro p q
        rw [rho_invariant, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
          rho_invariant]
        rfl }

/-- The tensor map of compatible arrows is again compatible. -/
def tensorMap {P' Q' : Coact A B} (f : Hom P P') (g : Hom Q Q') :
    Hom (tensor P Q) (tensor P' Q') where
  hom := TensorProduct.map f.hom g.hom
  comm := by
    change ∀ x : T, rho P' Q' (TensorProduct.map f.hom g.hom x) =
      AlgebraTensorModule.lTensor B B ((TensorProduct.map f.hom g.hom).restrictScalars A)
        (rho P Q x)
    refine generate P Q _ (by simp) ?_ ?_ ?_
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro b x hx
      simp only [map_smul, hx]
    · intro p q
      rw [rho_invariant, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
        TensorProduct.map_tmul]
      exact rho_invariant P' Q' (mapInvariants A B f.hom f.comm p)
        (mapInvariants A B g.hom g.comm q)

omit [Module.Flat A B] in
/-- On the canonical extension of a base module it suffices to test
compatibility on the generators 1 ⊗ m. -/
private theorem canonical_test {M : Type*} [AddCommGroup M] [Module A M]
    (f : B ⊗[A] M →ₗ[B] P.carrier)
    (h : ∀ m : M, P.datum.rho (f (1 ⊗ₜ[A] m)) = 1 ⊗ₜ[A] f (1 ⊗ₜ[A] m)) :
    Preserves A B (canonical A B M) P.datum f := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    have he : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul']
      change _ = (b * 1) ⊗ₜ[A] m
      rw [mul_one]
    rw [he, map_smul, map_smul, map_smul, map_smul, h]
    rfl

theorem recoverTensor_compatible :
    Preserves A B (canonical A B (Inv P ⊗[A] Inv Q)) (tensor P Q).datum
      (recoverTensor P Q).toLinearMap := by
  apply canonical_test (tensor P Q)
  intro m
  change rho P Q (recoverTensor P Q (1 ⊗ₜ[A] m)) = 1 ⊗ₜ[A] recoverTensor P Q (1 ⊗ₜ[A] m)
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul p q => rw [recoverTensor_tmul, one_smul, rho_invariant]

/-- Naturality of factorwise recovery already holds for a flat algebra. -/
theorem recoverTensor_natural {P' Q' : Coact A B} (f : Hom P P') (g : Hom Q Q')
    (z : B ⊗[A] (Inv P ⊗[A] Inv Q)) :
    TensorProduct.map f.hom g.hom (recoverTensor P Q z) =
      recoverTensor P' Q' (AlgebraTensorModule.lTensor B B
        (TensorProduct.map (mapInvariants A B f.hom f.comm) (mapInvariants A B g.hom g.comm)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul p q =>
      rw [recoverTensor_tmul, map_smul, TensorProduct.map_tmul, AlgebraTensorModule.lTensor_tmul,
        TensorProduct.map_tmul, recoverTensor_tmul, mapInvariants_val, mapInvariants_val]

end Flat

section Faithful
variable [Module.FaithfullyFlat A B]

/-- Transport the canonical invariant comparison through an equivariant
linear equivalence from a scalar extension. -/
def compare {M : Type v} [AddCommGroup M] [Module A M]
    (e : B ⊗[A] M ≃ₗ[B] P.carrier)
    (h : Preserves A B (canonical A B M) P.datum e.toLinearMap) :
    M ≃ₗ[A] Inv P :=
  LinearEquiv.ofBijective ((mapInvariants A B e.toLinearMap h).comp
    (baseEquiv A B M).toLinearMap) (by
      have hs : Preserves A B P.datum (canonical A B M) e.symm.toLinearMap :=
        GLCAmitsurModuleCategory.preserves_symm
          (P := (GLCAmitsurModuleCategory.extend A B).obj (ModuleCat.of A M)) (Q := P) e h
      suffices hi : Function.Bijective (mapInvariants A B e.toLinearMap h) from
        hi.comp (baseEquiv A B M).bijective
      constructor
      · intro x y hxy
        exact Subtype.ext (e.injective (congrArg Subtype.val hxy))
      · intro y
        exact ⟨mapInvariants A B e.symm.toLinearMap hs y, Subtype.ext (e.apply_symm_apply y.val)⟩)

/-- The binary comparison on the actual invariant submodules. -/
def tensorIso : Inv P ⊗[A] Inv Q ≃ₗ[A] Inv (tensor P Q) :=
  compare (tensor P Q) (recoverTensor P Q) (recoverTensor_compatible P Q)

theorem tensorIso_tmul (p : Inv P) (q : Inv Q) :
    (tensorIso P Q (p ⊗ₜ[A] q)).val = p.val ⊗ₜ[B] q.val := by
  change recoverTensor P Q (1 ⊗ₜ[A] (p ⊗ₜ[A] q)) = _
  rw [recoverTensor_tmul, one_smul]

/-- Recovering the product after comparison agrees with recovering
the factors separately, on every tensor. -/
theorem recover_tensor (z : B ⊗[A] (Inv P ⊗[A] Inv Q)) :
    recover A B (tensor P Q).carrier (tensor P Q).datum
      (AlgebraTensorModule.lTensor B B (tensorIso P Q).toLinearMap z) = recoverTensor P Q z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul p q =>
      rw [AlgebraTensorModule.lTensor_tmul, GLCAmitsurEffective.recover_tmul,
        LinearEquiv.coe_coe, tensorIso_tmul, recoverTensor_tmul]

/-- Naturality in both arguments for arbitrary compatible linear maps. -/
theorem tensorIso_natural {P' Q' : Coact A B} (f : Hom P P') (g : Hom Q Q') (z : Inv P ⊗[A] Inv Q) :
    mapInvariants A B (tensorMap P Q f g).hom (tensorMap P Q f g).comm (tensorIso P Q z) =
      tensorIso P' Q' (TensorProduct.map (mapInvariants A B f.hom f.comm)
        (mapInvariants A B g.hom g.comm) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    apply Subtype.ext
    rw [mapInvariants_val, tensorIso_tmul, TensorProduct.map_tmul, tensorIso_tmul]
    rfl

end Faithful

/-- The tensor unit on the cover, with the scalar coaction b ↦ b ⊗ 1. -/
def scalar (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Coact A B where
  carrier := B
  datum := {
    rho := {
      toFun := fun b => b ⊗ₜ[A] (1 : B)
      map_add' := fun b c => add_tmul b c _
      map_smul' := fun _ _ => rfl }
    counit_rho b := mul_one b
    coassoc _ := rfl }

/-- The scalar equalizer gives the unit comparison. -/
def unitIso (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] : A ≃ₗ[A] Inv (scalar A B) :=
  LinearEquiv.ofBijective ((Algebra.linearMap A B).codRestrict
    (invariants A B B (scalar A B).datum) (fun a =>
      ((GLCAmitsur.equalizer A B (algebraMap A B a)).mpr
        ⟨a, rfl, fun _ h => GLCAmitsur.scalar_injective A B h⟩).symm))
    ⟨fun _ _ h => GLCAmitsur.scalar_injective A B (congrArg Subtype.val h), by
      intro b
      have hb : b.val ⊗ₜ[A] (1 : B) = 1 ⊗ₜ[A] b.val := b.property
      obtain ⟨a, ha, _⟩ := (GLCAmitsur.equalizer A B b.val).mp hb.symm
      exact ⟨a, Subtype.ext ha⟩⟩

theorem unitIso_val [Module.FaithfullyFlat A B] (a : A) :
    (unitIso A B a).val = algebraMap A B a := rfl

/-- Recovery of the scalar comparison is the ordinary scalar-extension unitor. -/
theorem recover_unit [Module.FaithfullyFlat A B] (z : B ⊗[A] A) :
    recover A B B (scalar A B).datum
      (AlgebraTensorModule.lTensor B B (unitIso A B).toLinearMap z) =
      AlgebraTensorModule.rid A B B z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    rw [AlgebraTensorModule.lTensor_tmul, GLCAmitsurEffective.recover_tmul, LinearEquiv.coe_coe,
      unitIso_val, AlgebraTensorModule.rid_tmul, smul_eq_mul, Algebra.smul_def, mul_comm]

section Rank
open GLCFixedRankDescent
open GLCFiniteDescent (rankAtStalk_eq_fiber)
variable [Module.Flat A B] {m n : ℕ}

/-- The rank indices multiply. This tensor operation uses three
full subcategories, of ranks m, n and m * n respectively. -/
def tensorCover (X : Cover A B m) (Y : Cover A B n) : Cover A B (m * n) := by
  refine ⟨tensor X.obj Y.obj, ?_⟩
  obtain ⟨hf, hp, hr⟩ := X.property
  obtain ⟨hg, hq, hs⟩ := Y.property
  change Module.Finite B (X.obj.carrier ⊗[B] Y.obj.carrier) ∧
    Module.Projective B (X.obj.carrier ⊗[B] Y.obj.carrier) ∧
    ∀ p : PrimeSpectrum B, Module.rankAtStalk (X.obj.carrier ⊗[B] Y.obj.carrier) p = m * n
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  let K := Ideal.ResidueField p.asIdeal
  rw [rankAtStalk_eq_fiber, ← (tensorCompare B K X.obj.carrier Y.obj.carrier).finrank_eq,
    Module.finrank_tensorProduct, ← rankAtStalk_eq_fiber, ← rankAtStalk_eq_fiber, hr p, hs p]

end Rank

/-- The recovered tensor is finite projective with product rank on the base. -/
theorem fixedTensor_rank [Module.FaithfullyFlat A B] {m n : ℕ}
    (X : GLCFixedRankDescent.Cover A B m) (Y : GLCFixedRankDescent.Cover A B n) :
    Module.Finite A (Inv (tensor X.obj Y.obj)) ∧
      Module.Projective A (Inv (tensor X.obj Y.obj)) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk (Inv (tensor X.obj Y.obj)) p = m * n :=
  GLCFixedRankDescent.fixed_rank A B (m * n) (tensorCover X Y)

section Coherence
variable [Module.FaithfullyFlat A B]

/-- The two comparison routes agree after including the equalizers into
their ambient modules and applying the actual B-linear associator. -/
theorem tensorIso_assoc (R : Coact A B) (z : (Inv P ⊗[A] Inv Q) ⊗[A] Inv R) :
    TensorProduct.assoc B P.carrier Q.carrier R.carrier
      (tensorIso (tensor P Q) R
        (TensorProduct.map (tensorIso P Q).toLinearMap LinearMap.id z)).val =
    (tensorIso P (tensor Q R)
      (TensorProduct.map LinearMap.id (tensorIso Q R).toLinearMap
        (TensorProduct.assoc A (Inv P) (Inv Q) (Inv R) z))).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul w r =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, Submodule.coe_add, hx, hy]
    | tmul p q =>
      simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, tensorIso_tmul]
      rfl

/-- Compatibility with the left unitors, checked in the ambient module. -/
theorem tensorIso_lid (z : A ⊗[A] Inv P) :
    TensorProduct.lid B P.carrier (tensorIso (scalar A B) P
      (TensorProduct.map (unitIso A B).toLinearMap LinearMap.id z)).val =
      (TensorProduct.lid A (Inv P) z).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul a p =>
    rw [TensorProduct.map_tmul, tensorIso_tmul, TensorProduct.lid_tmul, LinearEquiv.coe_coe,
      unitIso_val, IsScalarTower.algebraMap_smul]
    rfl

/-- Compatibility with the right unitors, checked in the ambient module. -/
theorem tensorIso_rid (z : Inv P ⊗[A] A) :
    TensorProduct.rid B P.carrier (tensorIso P (scalar A B)
      (TensorProduct.map LinearMap.id (unitIso A B).toLinearMap z)).val =
      (TensorProduct.rid A (Inv P) z).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul p a =>
    rw [TensorProduct.map_tmul, tensorIso_tmul, TensorProduct.rid_tmul, LinearEquiv.coe_coe,
      unitIso_val, IsScalarTower.algebraMap_smul]
    rfl

end Coherence

end
end GLCAmitsurTensor
