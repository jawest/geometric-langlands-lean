import GLCEtaleFiniteAugmentation

namespace GLCJet.EtaleAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 240000

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

def baseIdeal (J : Ideal S) : Ideal R := J.comap (algebraMap R S)

def zeroForward (J : Ideal S) : (R ⧸ baseIdeal (R := R) J) →ₐ[R] (S ⧸ J) :=
  Ideal.quotientMapₐ J (Algebra.ofId R S) (le_refl _)

theorem zeroForward_mk (J : Ideal S) (r : R) :
    zeroForward J (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk J (algebraMap R S r) := rfl

def zeroEquiv (J : Ideal S)
    (h : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R S))) :
    (R ⧸ baseIdeal (R := R) J) ≃ₐ[R] (S ⧸ J) :=
  AlgEquiv.ofBijective (zeroForward J) ⟨
    Ideal.quotientMap_injective (I := J) (f := algebraMap R S),
    fun z => by
      obtain ⟨r, hr⟩ := h z
      exact ⟨Ideal.Quotient.mk _ r, hr⟩⟩

def zeroBackward (J : Ideal S)
    (h : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R S))) :
    S →ₐ[R] (R ⧸ baseIdeal (R := R) J) :=
  (zeroEquiv J h).symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J)

theorem zeroForward_zeroBackward (J : Ideal S)
    (h : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R S))) :
    (zeroForward J).comp (zeroBackward J h) = Ideal.Quotient.mkₐ R J := by
  ext s
  exact (zeroEquiv J h).apply_symm_apply (Ideal.Quotient.mk J s)

def finiteForward (J : Ideal S) (n : ℕ) :
    (R ⧸ (baseIdeal (R := R) J)^(n+1)) →ₐ[R] (S ⧸ J^(n+1)) :=
  Ideal.quotientMapₐ (J^(n+1)) (Algebra.ofId R S) <| Ideal.map_le_iff_le_comap.mp <| by
    change Ideal.map (algebraMap R S) ((baseIdeal (R := R) J)^(n+1)) ≤ J^(n+1)
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_comap_le (f := algebraMap R S) (K := J)) _

theorem finiteForward_mk (J : Ideal S) (n : ℕ) (r : R) :
    finiteForward J n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap R S r) := rfl

theorem finiteForward_reduce (J : Ideal S) (n : ℕ) :
    (quotientReduction (R := R) J n).comp (finiteForward J n) =
      (zeroForward J).comp (quotientReduction (R := R) (baseIdeal (R := R) J) n) := by
  ext z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

variable [Algebra.FormallyEtale R S]
variable (J : Ideal S)
variable (h : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R S)))

def finiteBackwardLift (n : ℕ) : S →ₐ[R] (R ⧸ (baseIdeal (R := R) J)^(n+1)) :=
  Algebra.FormallySmooth.liftOfSurjective (zeroBackward J h)
    (quotientReduction (R := R) (baseIdeal (R := R) J) n)
    (quotientReduction_surj (R := R) _ _)
    ⟨n+1, quotientReduction_ker_pow (R := R) _ _⟩

theorem finiteBackward_reduce (n : ℕ) :
    (quotientReduction (R := R) (baseIdeal (R := R) J) n).comp (finiteBackwardLift J h n) =
      zeroBackward J h :=
  Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _

theorem finiteBackward_kills_power (n : ℕ) (s : S) (hs : s ∈ J^(n+1)) :
    finiteBackwardLift J h n s = 0 := by
  let L := finiteBackwardLift J h n
  let K := RingHom.ker (quotientReduction (R := R) (baseIdeal (R := R) J) n).toRingHom
  have hle : J.map L.toRingHom ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change quotientReduction (R := R) (baseIdeal (R := R) J) n (L a) = 0
    have eq := DFunLike.congr_fun (finiteBackward_reduce J h n) a
    change quotientReduction (R := R) (baseIdeal (R := R) J) n (L a) = zeroBackward J h a at eq
    rw [eq,zeroBackward,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have him := Ideal.mem_map_of_mem L.toRingHom hs
  rw [Ideal.map_pow] at him
  have z := Ideal.pow_right_mono hle (n+1) him
  change L s ∈ RingHom.ker (quotientReduction (R := R) (baseIdeal (R := R) J) n).toRingHom^(n+1) at z
  rw [quotientReduction_ker_pow] at z
  exact Ideal.mem_bot.mp z

def finiteBackward (n : ℕ) :
    (S ⧸ J^(n+1)) →ₐ[R] (R ⧸ (baseIdeal (R := R) J)^(n+1)) :=
  Ideal.Quotient.liftₐ _ (finiteBackwardLift J h n) (finiteBackward_kills_power J h n)

theorem finite_backward_forward (n : ℕ) :
    (finiteBackward J h n).comp (finiteForward J n) = AlgHom.id R _ := by
  ext z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.commutes ((finiteBackward J h n).comp (finiteForward J n)) r

theorem finite_forward_backward (n : ℕ) :
    (finiteForward J n).comp (finiteBackward J h n) = AlgHom.id R _ := by
  have he : (finiteForward J n).comp (finiteBackwardLift J h n) =
      Ideal.Quotient.mkₐ R (J^(n+1)) := by
    apply (unique_of_surjective_nilpotent (quotientReduction (R := R) J n)
      (quotientReduction_surj (R := R) _ _) ⟨n+1, quotientReduction_ker_pow (R := R) _ _⟩).injective
    rw [← AlgHom.comp_assoc, finiteForward_reduce, AlgHom.comp_assoc, finiteBackward_reduce,
      zeroForward_zeroBackward]
    rfl
  ext z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun he a

/-- Formally étale extensions with the same reduction are already
isomorphic modulo every power of the augmentation ideal. -/
def formallyEtaleFiniteAugmentationEquiv (n : ℕ) :
    (R ⧸ (baseIdeal (R := R) J)^(n+1)) ≃ₐ[R] (S ⧸ J^(n+1)) :=
  { finiteForward J n with
    invFun := finiteBackward J h n
    left_inv := fun x => DFunLike.congr_fun (finite_backward_forward J h n) x
    right_inv := fun x => DFunLike.congr_fun (finite_forward_backward J h n) x }

end
end GLCJet.EtaleAugmentation
