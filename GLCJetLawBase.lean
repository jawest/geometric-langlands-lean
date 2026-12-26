import GLCJetGlueTransport

/-! Base extension between prescribed endpoint pullbacks, along a ring
map commuting with both points. -/
open TensorProduct
namespace GLCJet.Law
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000
open Glue
attribute [local instance] Glue.pullModule

variable {R B W M : Type} [CommRing R] [CommRing B] [CommRing W]
  [AddCommGroup M] [Module R M] (f : B →+* W)
  {p q : R →+* B} {p' q' : R →+* W}
  (hp : ∀ r, f (p r) = p' r) (hq : ∀ r, f (q r) = q' r)

def cancel (M : Type) [AddCommGroup M] [Module R M] (hp : ∀ r, f (p r) = p' r) :
    letI := f.toAlgebra
    W ⊗[B] Pull p M ≃ₗ[W] Pull p' M := by
  letI := f.toAlgebra
  letI := p.toAlgebra
  letI := p'.toAlgebra
  letI : IsScalarTower R B W := IsScalarTower.of_algebraMap_eq (fun r => (hp r).symm)
  exact AlgebraTensorModule.cancelBaseChange R B W W M

def send (hp : ∀ r, f (p r) = p' r) (z : Pull p M) : Pull p' M :=
  letI := f.toAlgebra
  cancel f M hp ((1 : W) ⊗ₜ[B] z)

theorem send_gen (x : M) : send f hp (gen p x) = gen p' x := by
  letI := f.toAlgebra
  letI := p.toAlgebra
  letI := p'.toAlgebra
  letI : IsScalarTower R B W := IsScalarTower.of_algebraMap_eq (fun r => (hp r).symm)
  change AlgebraTensorModule.cancelBaseChange R B W W M
    ((1:W) ⊗ₜ[B] ((1:B) ⊗ₜ[R] x)) = (1:W) ⊗ₜ[R] x
  rw [AlgebraTensorModule.cancelBaseChange_tmul,one_smul]

def extend (hp : ∀ r, f (p r) = p' r) (hq : ∀ r, f (q r) = q' r)
    (E : Pull p M ≃ₗ[B] Pull q M) : Pull p' M ≃ₗ[W] Pull q' M :=
  letI := f.toAlgebra
  (cancel f M hp).symm.trans ((LinearEquiv.baseChange B W _ _ E).trans (cancel f M hq))

theorem extend_send (E : Pull p M ≃ₗ[B] Pull q M) (x : Pull p M) :
    extend f hp hq E (send f hp x) = send f hq (E x) := by
  simp only [send,extend,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.baseChange,AlgebraTensorModule.congr_tmul,LinearEquiv.refl_apply]

variable {A U V : Type} [CommRing A] [CommRing U] [CommRing V] [Algebra R A]
  [Algebra B U] [Algebra W V] {m : Type} [Fintype m] [DecidableEq m]
  (g : U →+* V) (hs : ∀ b, g (algebraMap B U b) = algebraMap W V (f b))
  (e : A ⊗[R] M ≃ₗ[A] (m → A))
  {a b : A →+* U} {a' b' : A →+* V}
  (ha : ∀ r, algebraMap B U (p r) = a (algebraMap R A r))
  (hb : ∀ r, algebraMap B U (q r) = b (algebraMap R A r))
  (ha' : ∀ r, algebraMap W V (p' r) = a' (algebraMap R A r))
  (hb' : ∀ r, algebraMap W V (q' r) = b' (algebraMap R A r))
  (sa : ∀ x, g (a x) = a' x) (sb : ∀ x, g (b x) = b' x)

include hs sa in
theorem read_send (x : Pull p M) :
    Glue.read p' a' ha' e (send f hp x) = g ∘ Glue.read p a ha e x := by
  letI := f.toAlgebra
  induction x using generate p with
  | hz => simp [send, Function.comp_def]; rfl
  | ha x y hx hy =>
    have hh : send f hp (x+y) = send f hp x + send f hp y := by
      simp only [send,tmul_add,map_add]
    rw [hh,map_add,hx,hy,map_add]
    exact funext fun _ => (map_add g _ _).symm
  | hs c x hx =>
    have hh : send f hp (c • x) = f c • send f hp x := by
      unfold send
      rw [← smul_tmul, Algebra.smul_def, mul_one]
      change cancel f M hp ((f c) ⊗ₜ[B] x) = _
      rw [← map_smul,smul_tmul',smul_eq_mul,mul_one]
    rw [hh,map_smul,hx,map_smul,Glue.scalar,hs,← IsScalarTower.algebraMap_smul V]
  | hg x =>
    rw [send_gen,read_gen,read_gen]
    exact funext fun _ => (sa _).symm

include hs sa sb in
theorem read_extend (E : Pull p M ≃ₗ[B] Pull q M) (T : Matrix m m U)
    (h : ∀ z, Glue.read q b hb e (E z) = T.mulVecLin (Glue.read p a ha e z))
    (x : Pull p' M) :
    Glue.read q' b' hb' e (extend f hp hq E x) =
      (g.mapMatrix T).mulVecLin (Glue.read p' a' ha' e x) := by
  induction x using generate p' with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hs c x hx => rw [map_smul,map_smul,hx,map_smul,← IsScalarTower.algebraMap_smul V c,← IsScalarTower.algebraMap_smul V c,map_smul]
  | hg x =>
    rw [← send_gen f hp,extend_send,read_send f hq g hs e hb hb' sb,h,
      read_send f hp g hs e ha ha' sa]
    exact Glue.mv g _ _

end
end GLCJet.Law
