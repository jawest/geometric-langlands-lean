import GLCJetFrameNatural

/-! Compare pair and triple quotients through the two maps to a common overlap. -/
open TensorProduct KaehlerDifferential
namespace GLCJet.Overlap
open SecondDiagonal
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 1500
set_option synthInstance.maxHeartbeats 210000

variable (k A S : Type) [CommRing k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
local notation "f" => IsScalarTower.toAlgHom k A S
local notation "F" => Algebra.TensorProduct.map f f
local notation "T" => Algebra.TensorProduct.map f F

theorem pair_ideal :
    Ideal.map (AlgHom.toRingHom F) (ideal k A) ≤ ideal k S := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [← span_range_eq_ideal k A,Ideal.span_le]
  rintro _ ⟨a,rfl⟩
  change F ((1:A) ⊗ₜ[k] a - a ⊗ₜ[k] (1:A)) ∈ ideal k S
  rw [map_sub,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,map_one]
  exact one_smul_sub_smul_one_mem_ideal k (f a)

def pair (d : ℕ) : LocalChart.Jets k A d →+* LocalChart.Jets k S d :=
  Ideal.quotientMap (I := ideal k A ^ (d+1)) (ideal k S ^ (d+1)) (AlgHom.toRingHom F)
    (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono (pair_ideal k A S) _))

theorem left (d : ℕ) (a : A) : pair k A S d (LocalChart.left k A d a) =
    LocalChart.left k S d (algebraMap A S a) := by
  change LocalChart.q k S d (F (a ⊗ₜ[k] (1:A))) = _
  rw [Algebra.TensorProduct.map_tmul,map_one]
  rfl

theorem right (d : ℕ) (a : A) : pair k A S d (LocalChart.right k A d a) =
    LocalChart.right k S d (algebraMap A S a) := by
  change LocalChart.q k S d (F ((1:A) ⊗ₜ[k] a)) = _
  rw [Algebra.TensorProduct.map_tmul,map_one]
  rfl

theorem point (i : Fin 3) (a : A) :
    T (TripleChart.pointAt k A i a) = TripleChart.pointAt k S i (f a) := by
  fin_cases i
  · change T (a ⊗ₜ[k] ((1:A) ⊗ₜ[k] (1:A))) = _
    simp only [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  · change T ((1:A) ⊗ₜ[k] (a ⊗ₜ[k] (1:A))) = _
    simp only [Algebra.TensorProduct.map_tmul,map_one]
    rfl
  · change T ((1:A) ⊗ₜ[k] ((1:A) ⊗ₜ[k] a)) = _
    simp only [Algebra.TensorProduct.map_tmul,map_one]
    rfl

theorem triple_ideal :
    Ideal.map (AlgHom.toRingHom T) (totalIdeal k A) ≤ totalIdeal k S := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [← gen_eq_total k A,genIdeal,Ideal.span_le]
  have h (i : Fin 3) (a : A) :
      T (TripleChart.pointAt k A i a - TripleChart.pointAt k A 0 a) ∈ totalIdeal k S := by
    rw [map_sub,point,point]
    change collapse k S _ = 0
    rw [map_sub,TripleChart.collapse_pointAt,TripleChart.collapse_pointAt,sub_self]
  rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · exact h 1 a
  · exact h 2 a

def triple (d : ℕ) : TripleChart.Jets k A d →+* TripleChart.Jets k S d :=
  Ideal.quotientMap (I := totalIdeal k A ^ (d+1)) (totalIdeal k S ^ (d+1)) (AlgHom.toRingHom T)
    (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono (triple_ideal k A S) _))

theorem face (d : ℕ) (i j : Fin 3) :
    (GraphShear.face k S (d := d) i j).comp (pair k A S d) =
    (triple k A S d).comp (GraphShear.face k A i j) := by
  have atPoint (l : Fin 3) (a : A) : triple k A S d
      (TripleChart.q k A d (TripleChart.pointAt k A l a)) =
      TripleChart.q k S d (TripleChart.pointAt k S l (f a)) :=
    congrArg (TripleChart.q k S d) (point k A S l a)
  apply LocalChart.jet_hom_ext k A d
  · intro a
    change TripleChart.edgeJet k S d i j (pair k A S d (LocalChart.left k A d a)) =
      triple k A S d (TripleChart.edgeJet k A d i j (LocalChart.left k A d a))
    rw [left,TripleChart.edgeJet_left,TripleChart.edgeJet_left,atPoint]
    rfl
  · intro a
    change TripleChart.edgeJet k S d i j (pair k A S d (LocalChart.right k A d a)) =
      triple k A S d (TripleChart.edgeJet k A d i j (LocalChart.right k A d a))
    rw [right,TripleChart.edgeJet_right,TripleChart.edgeJet_right,atPoint]
    rfl

theorem cut {d e : ℕ} (h : e ≤ d) :
    (GraphShear.cut k S h).comp (pair k A S d) =
      (pair k A S e).comp (GraphShear.cut k A h) := by
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem inc (ω : Ω[A⁄k]) : pair k A S 1 (Diagonal.cotangentInclusion k A ω) =
    Diagonal.cotangentInclusion k S (KaehlerDifferential.map k k A S ω) := by
  have Hl (a : A) : pair k A S 1 (Diagonal.left k A a) =
      Diagonal.left k S (algebraMap A S a) := left k A S 1 a
  have Hr (a : A) : pair k A S 1 (Diagonal.right k A a) =
      Diagonal.right k S (algebraMap A S a) := right k A S 1 a
  have hω : ω ∈ Submodule.span A (Set.range (D k A)) := by rw [span_range_derivation];trivial
  induction hω using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨a,rfl⟩ := h
    rw [map_D,← Diagonal.right_sub_left,← Diagonal.right_sub_left,map_sub,Hl,Hr]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul a ω _ h =>
    rw [Diagonal.cotangent_left,map_mul,Hl,h,map_smul,← IsScalarTower.algebraMap_smul S,
      Diagonal.cotangent_left]

end
end GLCJet.Overlap
