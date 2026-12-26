import GLCJetGluePull
import GLCJetOverlapSections

/-! Comparing the two images of a section in the common frame on a double open. -/
open TensorProduct GLCJet.Overlap
namespace GLCJet.Glue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000

variable {J U W V : Type} [CommRing J] [CommRing U] [CommRing W] [CommRing V]
  [Algebra J U] [Algebra J W] {m : Type} [Fintype m] [DecidableEq m]

def act (J : Type) [CommRing J] [Algebra J U] (T : Matrix m m U) (h : IsUnit T) :
    (m → U) ≃ₗ[J] (m → U) :=
  (LinearEquiv.ofLinear h.unit.val.mulVecLin h.unit.inv.mulVecLin
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
        h.unit.val_inv,Matrix.one_mulVec,LinearMap.id_apply])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
        h.unit.inv_val,Matrix.one_mulVec,LinearMap.id_apply])).restrictScalars J

omit [DecidableEq m] in
theorem mv (f : U →+* V) (T : Matrix m m U) (x : m → U) :
    f ∘ (T.mulVecLin x) = (T.map f).mulVecLin (f ∘ x) :=
  funext (f.map_mulVec T x)

omit [Fintype m] [DecidableEq m] in
theorem scalar (f : U →+* V) (b : J) (x : m → U) :
    f ∘ (b • x) = f (algebraMap J U b) • (f ∘ x) := by
  funext i
  change f (b • x i) = f (algebraMap J U b) * f (x i)
  rw [Algebra.smul_def,map_mul]

variable (f : U →+* V) (g : W →+* V)
  (square : ∀ c : J, f (algebraMap J U c) = g (algebraMap J W c))

include square in
theorem move {R A B S M : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
    [Algebra R A] [Algebra R B] [Algebra A S] [Algebra B S] [AddCommGroup M] [Module R M]
    (e : A ⊗[R] M ≃ₗ[A] (m → A)) (e' : B ⊗[R] M ≃ₗ[B] (m → B))
    (H : Matrix m m S)
    (agree : ∀ x, H.mulVecLin (coords R A S e x) = coords R B S e' x)
    (p : R →+* J) (a : A →+* U) (b : B →+* W) (l : S →+* V)
    (ha : ∀ r, algebraMap J U (p r) = a (algebraMap R A r))
    (hb : ∀ r, algebraMap J W (p r) = b (algebraMap R B r))
    (hf : ∀ x, f (a x) = l (algebraMap A S x))
    (hg : ∀ x, g (b x) = l (algebraMap B S x)) (z : Pull p M) :
    (H.map l).mulVecLin (f ∘ read p a ha e z) = g ∘ read p b hb e' z := by
  induction z using generate p with
  | hz => simp [Function.comp_def]; exact Matrix.mulVec_zero _
  | ha x y hx hy =>
    rw [map_add,map_add,show f ∘ (_+_) = (f ∘ read p a ha e x) + (f ∘ read p a ha e y)
      from funext fun _ => map_add f _ _,map_add,hx,hy]
    exact funext fun _ => (map_add g _ _).symm
  | hs c x hx => rw [map_smul,map_smul,scalar,scalar,square,map_smul,hx]
  | hg x =>
    rw [read_gen,read_gen]
    have h := mv l H (coords R A S e x)
    rw [agree] at h
    simpa only [Function.comp_def,hf,hg,coords] using h.symm

include square in
omit [DecidableEq m] in
theorem clear_on (w c : J)
    (hloc : letI := g.toAlgebra; IsLocalization.Away (algebraMap J W w) V)
    (T : Matrix m m U) (T' : Matrix m m W) (H K : Matrix m m V)
    (a b : m → U) (a' b' : m → W)
    (hl : H.mulVecLin (f ∘ a) = g ∘ a') (hr : K.mulVecLin (f ∘ b) = g ∘ b')
    (ht : T'.map g * K = H * T.map f)
    (h : a = c • T.mulVecLin b) :
    ∃ n : ℕ, w^n • a' = w^n • (c • T'.mulVecLin b') := by
  have hh : g ∘ a' = g ∘ (c • T'.mulVecLin b') := by
    rw [← hl,h,scalar,scalar,square,mv,mv,map_smul,← hr]
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,ht]
  letI := g.toAlgebra
  letI : IsLocalization.Away (algebraMap J W w) V := hloc
  let S := Submonoid.powers (algebraMap J W w)
  let v := c • T'.mulVecLin b'
  have aux (i : m) : ∃ t : S, t.val * a' i = t.val * v i :=
    (IsLocalization.eq_iff_exists S V).mp (congrFun hh i)
  choose u hu using aux
  let t := ∏ i, u i
  obtain ⟨n,hn⟩ := t.property
  refine ⟨n,funext fun i => ?_⟩
  change w^n • a' i = w^n • v i
  rw [Algebra.smul_def,Algebra.smul_def,map_pow,show (algebraMap J W w)^n = t.val from hn]
  obtain ⟨q,hq⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ i) : u i ∣ t)
  change t = u i * q at hq
  rw [hq,mul_comm (u i),Submonoid.coe_mul,mul_assoc,mul_assoc,hu]

end
end GLCJet.Glue
