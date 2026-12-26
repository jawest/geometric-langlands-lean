import GLCJetTorResolution
import GLCJetUpperRing
import GLCJetMomentOverlap

/-! Resolve D at the actual upper point of the cone. The opposite first-order
direction detects a class after tensoring with the north chart. -/
namespace GLCJet.Excess
open TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

def chartModule : Module S T := Module.compHom T (north k).toRingHom
def pointModule : Module S D := Module.compHom D (Infiber.upperPoint k).toRingHom
attribute [local instance] chartModule pointModule

abbrev J := RingHom.ker (Infiber.upperPoint k).toRingHom

def aug : S →ₗ[S] D where
  toFun := Infiber.upperPoint k
  map_add' := map_add _
  map_smul' a b := map_mul (Infiber.upperPoint k) a b

theorem aug_onto : Function.Surjective (aug k) := by
  intro a
  refine ⟨algebraMap k S a.fst + algebraMap k S a.snd * eC k,?_⟩
  change Infiber.upperPoint k _ = a
  rw [map_add,map_mul,AlgHom.commutes,AlgHom.commutes,(Upper.upper_coords k).1]
  apply TrivSqZeroExt.ext
  · simp; rfl
  · rw [TrivSqZeroExt.snd_add,DualNumber.snd_mul]
    simp
    exact zero_add a.snd

theorem aug_exact : Function.Exact (d₁ (J k)) (aug k) := by
  intro a
  change aug k a = 0 ↔ a ∈ LinearMap.range (d₁ (J k))
  rw [image];rfl

def fRel : J k := ⟨fC k,(Upper.upper_coords k).2.1⟩
def hRel : J k := ⟨hC k,(Upper.upper_coords k).2.2⟩

def lower : S →+* D := (firstChart k).toRingHom.comp (south k).toRingHom
def residue : T →+* k := (Incidence.reduce k).comp (firstChart k).toRingHom

omit [CharZero k] in
theorem chart_x : firstChart k (x k) = 0 := by
  change Polynomial.eval₂ (Polynomial.aeval (0 : D)).toRingHom ε (Polynomial.C Polynomial.X) = _
  rw [Polynomial.eval₂_C]
  exact Polynomial.aeval_X _

omit [CharZero k] in
theorem chart_t : firstChart k (t k) = ε := Polynomial.eval₂_X _ _

omit [CharZero k] in
theorem lower_values : lower k (eC k) = 0 ∧ lower k (fC k) = ε ∧ lower k (hC k) = 0 := by
  change firstChart k (south k (eC k)) = 0 ∧ firstChart k (south k (fC k)) = ε ∧
    firstChart k (south k (hC k)) = 0
  simp [south_e,south_f,south_h,chart_x,chart_t]

theorem common : (Incidence.reduce k).comp (lower k) =
    (residue k).comp (north k).toRingHom := by
  change (Incidence.reduce k).comp (lower k) =
    (Incidence.reduce k).comp (Infiber.upperPoint k).toRingHom
  apply cone_ext
  · intro c
    change Incidence.reduce k (firstChart k (south k (algebraMap k S c))) =
      Incidence.reduce k (Infiber.upperPoint k (algebraMap k S c))
    rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  · change Incidence.reduce k (lower k (eC k)) = Incidence.reduce k (Infiber.upperPoint k (eC k))
    rw [(lower_values k).1,(Upper.upper_coords k).1,map_zero];rfl
  · change Incidence.reduce k (lower k (fC k)) = Incidence.reduce k (Infiber.upperPoint k (fC k))
    rw [(lower_values k).2.1,(Upper.upper_coords k).2.1,map_zero];rfl
  · change Incidence.reduce k (lower k (hC k)) = Incidence.reduce k (Infiber.upperPoint k (hC k))
    rw [(lower_values k).2.2,(Upper.upper_coords k).2.2]

theorem fst_zero (y : J k) : (lower k y.val).fst = 0 := by
  change ((Incidence.reduce k).comp (lower k)) y.val = 0
  rw [common]
  change Incidence.reduce k ((Infiber.upperPoint k).toRingHom y.val) = 0
  rw [RingHom.mem_ker.mp y.property,map_zero]

end
end GLCJet.Excess

/-! Signed cycle on the north affine chart. -/
namespace GLCJet.Excess
open TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

attribute [local instance] chartModule pointModule

def first : T ⊗[S] relations (J k) :=
  (2 : T) ⊗ₜ[S] Finsupp.single (fRel k) 1

def second : T ⊗[S] relations (J k) :=
  (x k) ⊗ₜ[S] Finsupp.single (hRel k) 1

theorem equal_sign :
    down (J k) T (first k) = -2 * x k ^ 2 * t k ∧
    down (J k) T (second k) = -2 * x k ^ 2 * t k := by
  rw [first,second,down_basis,down_basis]
  change north k (fC k) * 2 = _ ∧ north k (hC k) * x k = _
  rw [north_f,north_h]
  constructor <;> ring

theorem cycle : down (J k) T (first k - second k) = 0 := by
  rw [map_sub,(equal_sign k).1,(equal_sign k).2,sub_self]

end
end GLCJet.Excess

/-! The explicit signed class in the north chart gives an element of affine Tor₁. -/

namespace GLCJet.Excess
open CategoryTheory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

attribute [local instance] chartModule pointModule

abbrev affineTor := ((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S T)).obj (ModuleCat.of S D)

def affineIso : affineTor k ≅ ModuleCat.of S (HminusOne (J k) T) :=
  torIso (J k) T (aug k) (aug_exact k) (aug_onto k)

def signedClass : affineTor k :=
  (affineIso k).inv (cls (incoming (J k) T) (down (J k) T) (first k - second k) (cycle k))

end
end GLCJet.Excess

/-! The north class restricts by the actual localization morphism into Laurent Tor₁. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

def laurentModule : Module S L := Module.compHom L ((j).comp (north k).toRingHom)
attribute [local instance] laurentModule pointModule chartModule

def localizeNorth : T →ₗ[S] L where
  toFun := j
  map_add' := map_add _
  map_smul' a b := map_mul j (north k a) b

abbrev laurentTor := ((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S L)).obj (ModuleCat.of S D)

def openIso : laurentTor k ≅ ModuleCat.of S (HminusOne (J k) L) :=
  torIso (J k) L (aug k) (aug_exact k) (aug_onto k)

def laurentCycle (b : L) : L ⊗[S] relations (J k) :=
  (b * 2) ⊗ₜ[S] Finsupp.single (fRel k) 1 -
  (b * j (x k)) ⊗ₜ[S] Finsupp.single (hRel k) 1

theorem laurent_zero (b : L) : down (J k) L (laurentCycle k b) = 0 := by
  rw [laurentCycle,map_sub,down_basis,down_basis]
  change j (north k (fC k)) * (b * 2) - j (north k (hC k)) * (b * j (x k)) = 0
  rw [north_f,north_h,map_mul,map_neg,map_pow,map_mul,map_mul,map_neg,map_ofNat]
  ring

def laurentClass (b : L) : laurentTor k :=
  (openIso k).inv (cls (incoming (J k) L) (down (J k) L) (laurentCycle k b)
    (laurent_zero k b))

theorem north_image :
    move D (localizeNorth k) (signedClass k) = laurentClass k 1 := by
  apply tor_natural (J k) (aug k) (aug_exact k) (aug_onto k) (localizeNorth k)
    _ (cycle k) _ (laurent_zero k 1)
  rw [first,second,map_sub,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    laurentCycle,one_mul,one_mul]
  change (j 2) ⊗ₜ[S] _ - j (x k) ⊗ₜ[S] _ = _
  rw [map_ofNat]

def times (c : L) : L →ₗ[S] L where
  toFun := fun a => c * a
  map_add' _ _ := mul_add _ _ _
  map_smul' a b := mul_left_comm c (j (north k a)) b

theorem times_image (c b : L) :
    move D (times k c) (laurentClass k b) = laurentClass k (c*b) := by
  apply tor_natural (J k) (aug k) (aug_exact k) (aug_onto k) (times k c)
    _ (laurent_zero k b) _ (laurent_zero k (c*b))
  rw [laurentCycle,laurentCycle,map_sub,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul]
  simp only [times,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]

end
end GLCJet.Excess

/-! The reciprocal chart class and its precise Laurent transition factor. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

def reciprocalModule : Module S T := Module.compHom T (south k).toRingHom
attribute [local instance] laurentModule pointModule reciprocalModule

def localizeSouth : T →ₗ[S] L where
  toFun := change k
  map_add' := map_add _
  map_smul' a b := by
    change change k (south k a * b) = j (north k a) * change k b
    rw [map_mul]
    exact congrArg (· * change k b) (DFunLike.congr_fun (glue k) a)

def reciprocalCycle : T ⊗[S] relations (J k) :=
  (x k * 2) ⊗ₜ[S] Finsupp.single (fRel k) 1 -
    (1 : T) ⊗ₜ[S] Finsupp.single (hRel k) 1

theorem reciprocal_zero : down (J k) T (reciprocalCycle k) = 0 := by
  rw [reciprocalCycle,map_sub,down_basis,down_basis]
  change south k (fC k) * (x k * 2) - south k (hC k) * 1 = 0
  rw [south_f,south_h]
  ring

abbrev reciprocalTor := ((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S T)).obj (ModuleCat.of S D)

def reciprocalClass : reciprocalTor k :=
  (torIso (J k) T (aug k) (aug_exact k) (aug_onto k)).inv
    (cls (incoming (J k) T) (down (J k) T) (reciprocalCycle k) (reciprocal_zero k))

abbrev southOnOpen : laurentTor k := move D (localizeSouth k) (reciprocalClass k)

theorem south_image :
    southOnOpen k = laurentClass k (y k) := by
  apply tor_natural (J k) (aug k) (aug_exact k) (aug_onto k) (localizeSouth k)
    _ (reciprocal_zero k) _ (laurent_zero k (y k))
  rw [reciprocalCycle,map_sub,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    laurentCycle,mul_comm (y k) (j (x k)),xy]
  change (change k (x k * 2)) ⊗ₜ[S] _ - change k 1 ⊗ₜ[S] _ = _
  rw [map_mul,change_x,map_ofNat,map_one]

section
attribute [local instance 2500] chartModule
abbrev northOnOpen : laurentTor k := move D (localizeNorth k) (signedClass k)
end

theorem transition :
    move D (times k (j (x k))) (southOnOpen k) =
      northOnOpen k := by
  unfold northOnOpen
  rw [south_image,times_image,xy,north_image]

theorem transition_inv :
    move D (times k (y k)) (northOnOpen k) =
      southOnOpen k := by
  unfold northOnOpen
  rw [south_image,north_image,times_image,mul_one]

end
end GLCJet.Excess

/-! The two cyclic submodules in actual Tor groups, and restriction of any multiple. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

attribute [local instance] pointModule laurentModule

section
attribute [local instance] chartModule

def northAction : Module T (affineTor k) := scalar (north k).toRingHom D
attribute [local instance] northAction

def northSpan : Submodule T (affineTor k) := Submodule.span T {signedClass k}

def northRestrict : affineTor k →+ laurentTor k :=
  (move D (localizeNorth k)).hom.toAddMonoidHom

theorem north_times (p : T) :
    northRestrict k (p • signedClass k) = laurentClass k (j p) := by
  have e : (localizeNorth k).comp (mult (north k).toRingHom p) =
      (times k (j p)).comp (localizeNorth k) := LinearMap.ext (fun a => map_mul j p a)
  change (move D (mult (north k).toRingHom p) ≫ move D (localizeNorth k)) (signedClass k) = _
  rw [← move_comp,e,move_comp,ModuleCat.comp_apply,north_image,times_image,mul_one]
end

section
attribute [local instance] reciprocalModule

def southAction : Module T (reciprocalTor k) := scalar (south k).toRingHom D
attribute [local instance] southAction

def southSpan : Submodule T (reciprocalTor k) := Submodule.span T {reciprocalClass k}

def southRestrict : reciprocalTor k →+ laurentTor k :=
  (move D (localizeSouth k)).hom.toAddMonoidHom

theorem south_times (p : T) :
    southRestrict k (p • reciprocalClass k) = laurentClass k (change k p * y k) := by
  have e : (localizeSouth k).comp (mult (south k).toRingHom p) =
      (times k (change k p)).comp (localizeSouth k) :=
    LinearMap.ext (fun a => map_mul (change k) p a)
  change (move D (mult (south k).toRingHom p) ≫ move D (localizeSouth k)) (reciprocalClass k) = _
  rw [← move_comp,e,move_comp,ModuleCat.comp_apply]
  change move D (times k (change k p)) (southOnOpen k) = _
  rw [south_image,times_image]
end
end
end GLCJet.Excess
