import GLCTripleJetsLocalForward

open Algebra TensorProduct GLCJet.SecondDiagonal
namespace GLCJet.TripleChart
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ) (s : A)

def raw : Three k A →ₐ[k] Loc k A n s := (source k A n s).comp (q k A n)
def nilIdeal : Ideal (Loc k A n s) := Ideal.map (raw k A n s).toRingHom (totalIdeal k A)

theorem nilIdeal_power : nilIdeal k A n s ^ (n+1) = ⊥ := by
  rw [nilIdeal, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
  intro z hz
  change source k A n s (q k A n z) = 0
  have h : q k A n z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  rw [h, map_zero]

theorem unit0 : IsUnit (source k A n s (x0 k A n s)) := IsLocalization.Away.algebraMap_isUnit _
theorem unit1 : IsUnit (source k A n s (x1 k A n s)) :=
  unit_point1 k A n (source k A n s).toRingHom s (unit0 k A n s)
theorem unit2 : IsUnit (source k A n s (x2 k A n s)) :=
  unit_point2 k A n (source k A n s).toRingHom s (unit0 k A n s)

def liftE (e : A →ₐ[k] Loc k A n s) (h : IsUnit (e s)) : Base A s →ₐ[k] Loc k A n s :=
  { IsLocalization.Away.lift s (show IsUnit (e.toRingHom s) from h) with
    commutes' := fun a => by
      change IsLocalization.Away.lift (S := Base A s) s (g := e.toRingHom)
        (show IsUnit (e.toRingHom s) from h) (algebraMap k (Base A s) a) = _
      rw [IsScalarTower.algebraMap_apply k A (Base A s), IsLocalization.Away.lift_eq]
      exact e.commutes a }

theorem liftE_base (e : A →ₐ[k] Loc k A n s) (h : IsUnit (e s)) (a : A) :
    liftE k A n s e h (base k A s a) = e a :=
  IsLocalization.Away.lift_eq s (show IsUnit (e.toRingHom s) from h) a

def lift0 := liftE k A n s ((source k A n s).comp (x0 k A n)) (unit0 k A n s)
def lift1 := liftE k A n s ((source k A n s).comp (x1 k A n)) (unit1 k A n s)
def lift2 := liftE k A n s ((source k A n s).comp (x2 k A n)) (unit2 k A n s)

theorem lift0_base (a : A) :
    lift0 k A n s (base k A s a) = source k A n s (x0 k A n a) := liftE_base k A n s _ _ a
theorem lift1_base (a : A) :
    lift1 k A n s (base k A s a) = source k A n s (x1 k A n a) := liftE_base k A n s _ _ a
theorem lift2_base (a : A) :
    lift2 k A n s (base k A s a) = source k A n s (x2 k A n a) := liftE_base k A n s _ _ a

theorem lift_mod_diff (e f : A →ₐ[k] Loc k A n s) (he : IsUnit (e s)) (hf : IsUnit (f s))
    (h : ∀ a, f a - e a ∈ nilIdeal k A n s) (b : Base A s) :
    liftE k A n s f hf b - liftE k A n s e he b ∈ nilIdeal k A n s := by
  have H : (Ideal.Quotient.mk (nilIdeal k A n s)).comp (liftE k A n s f hf).toRingHom =
      (Ideal.Quotient.mk (nilIdeal k A n s)).comp (liftE k A n s e he).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext a
    change Ideal.Quotient.mk _ (liftE k A n s f hf (base k A s a)) =
      Ideal.Quotient.mk _ (liftE k A n s e he (base k A s a))
    rw [liftE_base, liftE_base]
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h a)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  exact sub_eq_zero.mpr (RingHom.congr_fun H b)

theorem diff1_lift (a : Base A s) : lift1 k A n s a - lift0 k A n s a ∈ nilIdeal k A n s := by
  apply lift_mod_diff
  intro b
  have h := Ideal.mem_map_of_mem (raw k A n s).toRingHom
    (gen_le_total k A (diff1_in_gen k A b))
  change raw k A n s (point1 k A b - point0 k A b) ∈ nilIdeal k A n s at h
  rw [map_sub] at h
  exact h

theorem diff2_lift (a : Base A s) : lift2 k A n s a - lift0 k A n s a ∈ nilIdeal k A n s := by
  apply lift_mod_diff
  intro b
  have h := Ideal.mem_map_of_mem (raw k A n s).toRingHom
    (gen_le_total k A (diff2_in_gen k A b))
  change raw k A n s (point2 k A b - point0 k A b) ∈ nilIdeal k A n s at h
  rw [map_sub] at h
  exact h

def liftThree : Three k (Base A s) →ₐ[k] Loc k A n s :=
  threeMap k (Base A s) (lift0 k A n s) (lift1 k A n s) (lift2 k A n s)

theorem liftThree_0 (a : Base A s) :
    liftThree k A n s (point0 k (Base A s) a) = lift0 k A n s a := by
  change liftThree k A n s (a ⊗ₜ[k] ((1 : Base A s) ⊗ₜ[k] (1 : Base A s))) = _
  rw [liftThree, threeMap_tmul, map_one, map_one, mul_one, mul_one]
theorem liftThree_1 (a : Base A s) :
    liftThree k A n s (point1 k (Base A s) a) = lift1 k A n s a := by
  change liftThree k A n s ((1 : Base A s) ⊗ₜ[k] (a ⊗ₜ[k] (1 : Base A s))) = _
  rw [liftThree, threeMap_tmul, map_one, map_one, mul_one, one_mul]
theorem liftThree_2 (a : Base A s) :
    liftThree k A n s (point2 k (Base A s) a) = lift2 k A n s a := by
  change liftThree k A n s ((1 : Base A s) ⊗ₜ[k] ((1 : Base A s) ⊗ₜ[k] a)) = _
  rw [liftThree, threeMap_tmul, map_one, map_one, one_mul, one_mul]

theorem liftThree_ideal :
    Ideal.map (liftThree k A n s).toRingHom (totalIdeal k (Base A s)) ≤ nilIdeal k A n s := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [← gen_eq_total k (Base A s), genIdeal, Ideal.span_le]
  rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · change liftThree k A n s (point1 k (Base A s) a - point0 k (Base A s) a) ∈ nilIdeal k A n s
    rw [map_sub, liftThree_1, liftThree_0]
    exact diff1_lift k A n s a
  · change liftThree k A n s (point2 k (Base A s) a - point0 k (Base A s) a) ∈ nilIdeal k A n s
    rw [map_sub, liftThree_2, liftThree_0]
    exact diff2_lift k A n s a

theorem liftThree_kills (z : Three k (Base A s))
    (hz : z ∈ totalIdeal k (Base A s) ^ (n+1)) : liftThree k A n s z = 0 := by
  have H : Ideal.map (liftThree k A n s).toRingHom (totalIdeal k (Base A s) ^ (n+1)) ≤ ⊥ := by
    rw [Ideal.map_pow, ← nilIdeal_power k A n s]
    exact Ideal.pow_right_mono (liftThree_ideal k A n s) _
  exact Ideal.mem_bot.mp (H (Ideal.mem_map_of_mem (liftThree k A n s).toRingHom hz))

def backward : BaseJets k A n s →ₐ[k] Loc k A n s :=
  Ideal.Quotient.liftₐ _ (liftThree k A n s) (liftThree_kills k A n s)

theorem backward_q (z : Three k (Base A s)) :
    backward k A n s (q k (Base A s) n z) = liftThree k A n s z := rfl

theorem backward_0 (a : Base A s) :
    backward k A n s (x0 k (Base A s) n a) = lift0 k A n s a := by
  change backward k A n s (q k (Base A s) n (point0 k (Base A s) a)) = _
  rw [backward_q, liftThree_0]
theorem backward_1 (a : Base A s) :
    backward k A n s (x1 k (Base A s) n a) = lift1 k A n s a := by
  change backward k A n s (q k (Base A s) n (point1 k (Base A s) a)) = _
  rw [backward_q, liftThree_1]
theorem backward_2 (a : Base A s) :
    backward k A n s (x2 k (Base A s) n a) = lift2 k A n s a := by
  change backward k A n s (q k (Base A s) n (point2 k (Base A s) a)) = _
  rw [backward_q, liftThree_2]

end
end GLCJet.TripleChart
