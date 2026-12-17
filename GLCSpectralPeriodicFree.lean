import GLCSpectralPeriodValue

/-!
# Vanishing of degree-zero fractions on free shifts

The operator picking off the ε coefficient contracts ε multiplication.
For a map f from P, the source and target contractions give a signed
homotopy from the next representative f ∘ step to zero.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable (k : Type u) [Field k]

def epsStrip : Module.End k k[ε] where
  toFun a := TrivSqZeroExt.inl a.snd
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp
  map_smul' r a := by apply TrivSqZeroExt.ext <;> simp

theorem epsStrip_law (a : k[ε]) : ε * epsStrip k a + epsStrip k (ε*a) = a := by
  apply TrivSqZeroExt.ext <;> simp [epsStrip]

theorem epsStrip_degree (i : ℤ) (a : k[ε]) (ha : a ∈ part k i) :
    epsStrip k a ∈ part k (i+1) := ⟨fun h => ha.2 (by omega), fun _ => rfl⟩

def sourceStrip := (step k).comp (contract k)

theorem sourceStrip_law (x : P k) :
    (ε : k[ε]) • sourceStrip k x + sourceStrip k ((ε : k[ε]) • x) = x := by
  apply Finsupp.ext
  intro n
  exact epsStrip_law k (x n)

theorem sourceStrip_degree (j : ℤ) (x : P k) (hx : x ∈ piece k j) :
    sourceStrip k x ∈ piece k (j+1) := by
  rw [show j+1 = j-1+2 by omega]
  exact step_degree k (contract_degree k hx)

variable {k} {X : DG k}

structure SplitAction (X : DG k) where
  trivialD : ∀ x, X.M.diff x = 0
  strip : Module.End k X.V
  degree : ∀ i, ∀ x ∈ X.M.gr i, strip x ∈ X.M.gr (i+1)
  eqn : ∀ x, X.M.act (strip x) + strip (X.M.act x) = x

def regularSplit (K : Type u) [Field K] : SplitAction (regular K) :=
  ⟨fun _ => rfl, epsStrip K, epsStrip_degree K, epsStrip_law K⟩

def translatedSplit (s : SplitAction X) (i : ℤ) : SplitAction (translated i X) where
  trivialD x := by change sign k i • X.M.diff x = 0; rw [s.trivialD,smul_zero]
  strip := sign k i • s.strip
  degree j x hx := by
    change sign k i • s.strip x ∈ X.M.gr (j+1+i)
    rw [add_right_comm]
    exact Submodule.smul_mem _ _ (s.degree (j+i) _ hx)
  eqn x := by
    change sign k i • X.M.act (sign k i • s.strip x) +
      sign k i • s.strip (sign k i • X.M.act x) = x
    rw [map_smul,map_smul,sign_twice,sign_twice,s.eqn]

def zeroProbeRep (X : DG k) (n : ℕ) : resolved k ⟶ evenObj n X :=
  ⟨0,fun _ _ _ => Submodule.zero_mem _,by simp,by simp⟩

theorem advance_null (s : SplitAction X) (n : ℕ) (f : resolved k ⟶ evenObj n X) :
    DGht (advanceRep (X := X) (n := n) f) (zeroProbeRep X (n+1)) := by
  have kill (x : P k) : f.val ((ε : k[ε]) • x) = 0 := by
    have e : f.val ((ε : k[ε]) • step k (insertZero k x)) =
        X.M.diff (f.val (insertZero k x)) := f.property.2.2 _
    rwa [step_insert,s.trivialD] at e
  have ka (x : P k) : X.M.act (f.val x) = 0 :=
    (f.property.2.1 x).symm.trans (kill x)
  let h := f.val.comp (sourceStrip k) - s.strip.comp f.val
  have ha (x : P k) : h ((ε : k[ε]) • x) = f.val x := by
    change f.val (sourceStrip k ((ε : k[ε]) • x)) - s.strip (f.val ((ε : k[ε]) • x)) = _
    rw [kill,map_zero,sub_zero]
    have e := congrArg f.val (sourceStrip_law k x)
    rwa [map_add,kill,zero_add] at e
  refine ⟨h, ?_, ?_, ?_⟩
  · intro j x hx
    change h x ∈ X.M.gr (j-1+2*((n+1 : ℕ) : ℤ))
    rw [show j-1+2*((n+1 : ℕ) : ℤ) = j+1+2*n by omega]
    refine Submodule.sub_mem _ (f.property.1 _ _ (sourceStrip_degree k _ _ hx)) ?_
    rw [add_right_comm]
    exact s.degree (j+2*n) _ (f.property.1 _ _ hx)
  · intro x
    change h ((ε : k[ε]) • x) = -X.M.act (f.val (sourceStrip k x) - s.strip (f.val x))
    have e := s.eqn (f.val x)
    rw [ka,map_zero,add_zero] at e
    rw [ha,map_sub,ka,e,zero_sub,neg_neg]
  · intro x
    change X.M.diff (h x) + h ((ε : k[ε]) • step k x) = f.val (step k x) - 0
    rw [s.trivialD,ha,zero_add,sub_zero]

theorem split_fractions (s : SplitAction X) : Subsingleton (fractions X) := by
  let z (n : ℕ) : evenProbe X n := Quotient.mk _ (zeroProbeRep X n)
  have eq (n : ℕ) (a : evenProbe X n) : advance X n a = z (n+1) := by
    induction a using Quotient.inductionOn with
    | _ f => exact Quotient.sound ((ht_iff _ _).mpr (advance_null s n f))
  have all (n : ℕ) (a : evenProbe X n) : fraction X n a = fraction X 0 (z 0) := by
    induction n with
    | zero => rw [fraction_next _ 0 a,fraction_next _ 0 (z 0),eq,eq]
    | succ n ih =>
      have e : fraction X (n+1) a = fraction X (n+1) (z (n+1)) := by
        rw [fraction_next _ _ a,fraction_next _ _ (z _),eq,eq]
      rw [e,← eq n (z n),← fraction_next,ih]
  constructor
  rintro ⟨i,a⟩ ⟨j,b⟩
  exact (all i a).trans (all j b).symm

theorem periodic_free (K : Type u) [Field K] (n : ℤ) :
    Subsingleton (fractions (translated n (regular K))) :=
  split_fractions (translatedSplit (regularSplit K) n)

theorem periodic_cone (K : Type u) [Field K] : Subsingleton (fractions (periodCone K)) := by
  haveI : IsIso ((periodic K).map (kernelLeg K)) := periodic_inverts K _ (kernelLeg_qis K)
  exact (asIso ((periodic K).map (kernelLeg K))).toEquiv.subsingleton_congr.mp
    (periodic_free K 1)

end
end GLCSpectral
