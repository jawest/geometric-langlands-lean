import GLCJetFiniteTranslation

/-! Evaluate a sequence on actual principal parts, with their restriction and face maps. -/
namespace GLCJet.Translation
open SecondDiagonal EtalePolynomialFaces KaehlerDifferential Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
variable {m : Type*} [Fintype m] [DecidableEq m]
variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

def sumAt (a : ℕ → Matrix m m A) (n : ℕ) (f : A →+* R) (s : R) :=
  series n s (fun i => f.mapMatrix (a i))

theorem map_sumAt (a : ℕ → Matrix m m A) (n : ℕ) (f : A →+* R)
    (s : R) (g : R →+* S) :
    g.mapMatrix (sumAt a n f s) = sumAt a n (g.comp f) (g s) := by
  rw [sumAt,sumAt,series,series,map_sum]
  apply sum_congr rfl
  intro i _
  apply Matrix.ext
  intro p q
  exact (map_mul g (s^i) (f (a i p q))).trans
    (congrArg (fun b => b * g (f (a i p q))) (map_pow g s i))

variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
local notation "L" => fun n => AlgHom.toRingHom (LocalChart.left k A n)
local notation "R₀" => fun n => AlgHom.toRingHom (LocalChart.right k A n)

def pair (n : ℕ) (x : A) (a : ℕ → Matrix m m A) :=
  sumAt a n ((L) n) ((R₀) n x - (L) n x)

theorem pair_cut {e n : ℕ} (h : e ≤ n) (x : A) (a : ℕ → Matrix m m A) :
    (actualPairRestrict k A h).mapMatrix (pair k A n x a) = pair k A e x a := by
  let f := actualPairRestrict k A h
  have l : f.comp ((L) n) = (L) e := RingHom.ext fun _ => rfl
  have p : f ((R₀) n x) = (R₀) e x := rfl
  have q : f ((L) n x) = (L) e x := rfl
  have hd : ((R₀) e x - (L) e x)^(e+1) = 0 := by
    change (Ideal.Quotient.mk ((ideal k A)^(e+1)) (LocalChart.upper k A x) -
      Ideal.Quotient.mk ((ideal k A)^(e+1)) (LocalChart.lower k A x))^(e+1) = 0
    rw [← map_sub,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (one_smul_sub_smul_one_mem_ideal k x) (e+1))
  rw [pair,pair,map_sumAt,l,map_sub,p,q,sumAt,sumAt,series,series]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (mt mem_range.mpr hi)) hd,zero_smul]

theorem normalized (n : ℕ) (x : A) (a : ℕ → Matrix m m A) (h : a 0 = 1) :
    (actualPairRestrict k A (Nat.zero_le n)).mapMatrix (pair k A n x a) = 1 := by
  rw [pair_cut,pair,sumAt,series]
  simp [h]

variable (n : ℕ)
local notation "T" => TripleChart.Jets k A n

def point (i : Fin 3) : A →+* T :=
  ((TripleChart.q k A n).comp (TripleChart.pointAt k A i)).toRingHom

theorem edge (x : A) (a : ℕ → Matrix m m A) (i j : Fin 3) :
    (TripleChart.edgeJet k A n i j).toRingHom.mapMatrix (pair k A n x a) =
    sumAt a n (point k A n i) (point k A n j x - point k A n i x) := by
  let f := (TripleChart.edgeJet k A n i j).toRingHom
  have l : f.comp ((L) n) = point k A n i :=
    RingHom.ext fun y => TripleChart.edgeJet_left k A n i j y
  have p : f ((R₀) n x) = point k A n j x := TripleChart.edgeJet_right k A n i j x
  have q : f ((L) n x) = point k A n i x := TripleChart.edgeJet_left k A n i j x
  rw [pair,map_sumAt,l,map_sub,p,q]

theorem cocycle (x u : A) (a : ℕ → Matrix m m A)
    (law : ∀ {S : Type} [CommRing S] (I : Ideal S), I^(n+1) = ⊥ →
      ∀ (f g : A →+* S), g u - f u ∈ I → ∀ t ∈ I,
        sumAt a n f (g x - f x) * sumAt a n g t = sumAt a n f (g x - f x + t)) :
    actualCocycle k A n (pair k A n x a) := by
  let I := Ideal.map (TripleChart.q k A n).toRingHom (totalIdeal k A)
  have hi : I^(n+1) = ⊥ := by
    change (Ideal.map (Ideal.Quotient.mk ((totalIdeal k A)^(n+1))) (totalIdeal k A))^(n+1) = ⊥
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  have jump (i j : Fin 3) (b : A) : point k A n j b - point k A n i b ∈ I := by
    have h : TripleChart.pointAt k A j b - TripleChart.pointAt k A i b ∈ totalIdeal k A := by
      change collapse k A _ = 0
      rw [map_sub,TripleChart.collapse_pointAt,TripleChart.collapse_pointAt,sub_self]
    have v := Ideal.mem_map_of_mem (TripleChart.q k A n).toRingHom h
    rw [map_sub] at v
    exact v
  rw [actualCocycle,edge,edge,edge, law I hi _ _ (jump 0 1 u) _ (jump 1 2 x),
    add_comm (point k A n 1 x - point k A n 0 x),sub_add_sub_cancel]

end
end GLCJet.Translation
