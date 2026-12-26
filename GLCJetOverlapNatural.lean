import GLCJetOverlapFlat

/-! The ordered overlap equation, with no separate horizontal or flatness
assumption on either restricted transition. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Overlap
open ChartComparison EtalePolynomialFaces
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 1550
set_option synthInstance.maxHeartbeats 210000

variable (k A S : Type) [CommRing k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra k S] [Algebra A S] [IsScalarTower k A S]

def localizedChart (c : Chart k A) (a : A) [IsLocalization.Away a S] : Chart k S := by
  let P := MvPolynomial (Fin 2) k
  letI : Algebra P A := c.alg
  letI := c.tower
  letI := c.etale
  letI : Algebra P S := ((algebraMap A S).comp (algebraMap P A)).toAlgebra
  letI : IsScalarTower P A S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  refine ⟨inferInstance,IsScalarTower.of_algebraMap_eq ?_,Algebra.FormallyEtale.comp P A S⟩
  intro r
  rw [IsScalarTower.algebraMap_apply k A S,IsScalarTower.algebraMap_apply k P A]
  rfl

variable (R B : Type) [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R A] [Algebra R B] [Algebra R S] [Algebra B S]
  [IsScalarTower k R A] [IsScalarTower k R B] [IsScalarTower k R S] [IsScalarTower k B S]
  [IsScalarTower R A S] [IsScalarTower R B S] [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ S]
variable {M : Type} [AddCommGroup M] [Module R M] {m : Type} [Fintype m] [DecidableEq m]

theorem compare (C : M →+ (Ω[R⁄k] ⊗[R] M)) (hc : Leibniz k R M C) (fc : GLCCurveFlat.Flat C hc)
    (e : (A ⊗[R] M) ≃ₗ[A] (m → A)) (j : (B ⊗[R] M) ≃ₗ[B] (m → B))
    (E : (m → A) →+ (Ω[A⁄k] ⊗[A] (m → A))) (J : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B)))
    (he : Leibniz k A (m → A) E) (hj : Leibniz k B (m → B) J)
    (h : Restricts C e E) (h' : Restricts C j J)
    (H : Matrix m m S) (agree : ∀ x, H.mulVecLin (coords R A S e x) = coords R B S j x)
    (c : Chart k A) (c' : Chart k B) (a : A) [IsLocalization.Away a S] (d : ℕ) :
    restrict k B S J c' d * H.map (LocalChart.right k S d) =
      H.map (LocalChart.left k S d) * restrict k A S E c d := by
  have fe := restriction_flat k R A e C E hc he h fc
  have fj := restriction_flat k R B j C J hc hj h' fc
  cases d with
  | zero =>
    rw [restrict,restrict,FrameNatural.zero_order k A E he fe,FrameNatural.zero_order k B J hj fj,
      map_one,map_one,Matrix.one_mul,Matrix.mul_one]
    apply Matrix.ext
    intro i l
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [Nat.zero_add,pow_one]
    exact one_smul_sub_smul_one_mem_ideal k (H i l)
  | succ d =>
    let u := localizedChart k A S c a
    letI := u.alg
    letI := u.tower
    letI := u.etale
    have hd : 1 ≤ d+1 := Nat.succ_le_succ (Nat.zero_le d)
    obtain ⟨p,p0,p1⟩ := properties k A S E he fe c (d+1)
    obtain ⟨q,q0,q1⟩ := properties k B S J hj fj c' (d+1)
    exact GraphShear.natural_of_unique k S hd
      (actual_etale_cocycle_first_jet_unique k (Fin 2) S _ hd) _ _ p q p0 q0
      _ _ (p1 hd) (q1 hd) H (transition k R A S e C E B j J H he hj h h' agree)

end
end GLCJet.Overlap
