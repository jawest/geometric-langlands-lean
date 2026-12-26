import GLCJetCubicCompose
import GLCJetOneDirection

/-! Actual order-three one-direction transport and its face maps. -/
namespace GLCJet.Cubic
open SecondDiagonal EtalePolynomialFaces KaehlerDifferential
noncomputable section
universe u
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "I" => ideal k A
local notation "M" => Matrix m m A
local notation "L" => AlgHom.toRingHom (LocalChart.left k A 3)
local notation "R" => AlgHom.toRingHom (LocalChart.right k A 3)
local notation "T" => TripleChart.Jets k A 3

def transport (x : A) (U Q C : M) : Matrix m m (actualPair k A 3) :=
  Cubic.jet (R x - L x) ((L).mapMatrix U)
    ((L).mapMatrix Q) ((L).mapMatrix C)

theorem invertible (x : A) (U Q C : M) : IsUnit (transport k A x U Q C) := by
  let f := Ideal.Quotient.mk (I^4)
  have hi : (Ideal.map f I)^4 ≤ ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  apply Cubic.unit (Ideal.map f I) hi
  have h := Ideal.mem_map_of_mem f (one_smul_sub_smul_one_mem_ideal k x)
  rw [map_sub] at h
  exact h

theorem cut (x : A) (U Q C : M) :
    (actualPairRestrict k A (show 2 ≤ 3 by decide)).mapMatrix (transport k A x U Q C) = OneStep.transport k A x U Q := by
  let f := actualPairRestrict k A (show 2 ≤ 3 by decide)
  have nat (s : actualPair k A 3) (N : Matrix m m (actualPair k A 3)) :
      f.mapMatrix (s • N) = f s • f.mapMatrix N :=
    Matrix.ext fun i j => map_mul f s (N i j)
  rw [transport,Cubic.jet,map_add,OneStep.map_jet,nat,map_pow,map_sub]
  have hd : (LocalChart.right k A 2 x - LocalChart.left k A 2 x)^3 = 0 := by
    change (Ideal.Quotient.mk (I^3) (LocalChart.upper k A x) -
      Ideal.Quotient.mk (I^3) (LocalChart.lower k A x))^3 = 0
    rw [← map_sub,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (one_smul_sub_smul_one_mem_ideal k x) 3)
  change OneStep.transport k A x U Q + (LocalChart.right k A 2 x - LocalChart.left k A 2 x)^3 • _ = _
  rw [hd,zero_smul,add_zero]

theorem normalized (x : A) (U Q C : M) :
    (actualPairRestrict k A (Nat.zero_le 3)).mapMatrix (transport k A x U Q C) = 1 := by
  have f (y : actualPair k A 3) :
      actualPairRestrict k A (Nat.zero_le 3) y =
      actualPairRestrict k A (Nat.zero_le 2)
        (actualPairRestrict k A (show 2 ≤ 3 by decide) y) := by
    exact (Ideal.Quotient.factor_comp_apply _ _ y).symm
  have e : (actualPairRestrict k A (Nat.zero_le 3)).mapMatrix (transport k A x U Q C) =
      (actualPairRestrict k A (Nat.zero_le 2)).mapMatrix
        ((actualPairRestrict k A (show 2 ≤ 3 by decide)).mapMatrix (transport k A x U Q C)) :=
    Matrix.ext fun i j => f (transport k A x U Q C i j)
  rw [e,cut]
  exact OneStep.normalized k A x U Q

def pt (i : Fin 3) : A →+* T := ((TripleChart.q k A 3).comp
  (TripleChart.pointAt k A i)).toRingHom

def aug : Ideal T := Ideal.map (TripleChart.q k A 3).toRingHom (totalIdeal k A)

theorem fourth : (aug k A) ^ 4 ≤ ⊥ := by
  change Ideal.map (Ideal.Quotient.mk (totalIdeal k A ^ 4)) (totalIdeal k A) ^ 4 ≤ ⊥
  rw [← Ideal.map_pow,Ideal.map_quotient_self]

theorem change_mem (i j : Fin 3) (b : A) : pt k A j b - pt k A i b ∈ aug k A := by
  have h : TripleChart.pointAt k A j b - TripleChart.pointAt k A i b ∈ totalIdeal k A := by
    change collapse k A _ = 0
    rw [map_sub,TripleChart.collapse_pointAt,TripleChart.collapse_pointAt,sub_self]
  have v := Ideal.mem_map_of_mem (TripleChart.q k A 3).toRingHom h
  rw [map_sub] at v
  exact v

def s₀₁ (x : A) := pt k A 1 x - pt k A 0 x

/-- Move a second-order scalar Taylor equality to edge 01 modulo the cube. -/
theorem remainder (x a b c : A)
    (h : LocalChart.right k A 2 a - LocalChart.left k A 2 a -
      (LocalChart.right k A 2 x - LocalChart.left k A 2 x) * LocalChart.left k A 2 b -
      (LocalChart.right k A 2 x - LocalChart.left k A 2 x)^2 * LocalChart.left k A 2 c = 0) :
    pt k A 1 a - pt k A 0 a - s₀₁ k A x * pt k A 0 b - (s₀₁ k A x)^2 * pt k A 0 c ∈ (aug k A)^3 := by
  let e := (TripleChart.edge k A 0 1).toRingHom
  let q := (TripleChart.q k A 3).toRingHom
  let f := q.comp e
  have hf : Ideal.map f I ≤ aug k A := by
    rw [show f = q.comp e from rfl,← Ideal.map_map]
    exact Ideal.map_mono (TripleChart.edge_ideal k A 0 1)
  let r := LocalChart.upper k A
  let l := LocalChart.lower k A
  have v : r a - l a - (r x - l x) * l b -
      (r x - l x)^2 * l c ∈ I^3 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_sub,map_sub,map_mul,map_sub,map_mul,map_pow,map_sub]
    exact h
  have t := Ideal.mem_map_of_mem f v
  rw [Ideal.map_pow] at t
  have p (y : A) : f (r y) = pt k A 1 y := TripleChart.edgeJet_right k A 3 0 1 y
  have z (y : A) : f (l y) = pt k A 0 y := TripleChart.edgeJet_left k A 3 0 1 y
  rw [map_sub,map_sub,map_sub,map_mul,map_sub,map_mul,map_pow,map_sub,p,p,z,z,z,z] at t
  exact Ideal.pow_right_mono hf 3 t

theorem edge (x : A) (U Q C : M) (i j : Fin 3) :
    (TripleChart.edgeJet k A 3 i j).toRingHom.mapMatrix (transport k A x U Q C) =
    Cubic.jet (pt k A j x - pt k A i x)
      ((pt k A i).mapMatrix U) ((pt k A i).mapMatrix Q)
      ((pt k A i).mapMatrix C) := by
  let f := (TripleChart.edgeJet k A 3 i j).toRingHom
  have p (a : A) : f (R a) = pt k A j a := TripleChart.edgeJet_right k A 3 i j a
  have z (a : A) : f (L a) = pt k A i a := TripleChart.edgeJet_left k A 3 i j a
  have b (V : M) : f.mapMatrix ((L).mapMatrix V) = (pt k A i).mapMatrix V :=
    Matrix.ext fun a c => TripleChart.edgeJet_left k A 3 i j (V a c)
  have nat (s : actualPair k A 3) (N : Matrix m m (actualPair k A 3)) :
      f.mapMatrix (s • N) = f s • f.mapMatrix N :=
    Matrix.ext fun a c => map_mul f s (N a c)
  have sm : f.mapMatrix ((R x - L x)^3 • (L).mapMatrix C) =
      (pt k A j x - pt k A i x)^3 • (pt k A i).mapMatrix C := by
    rw [nat,map_pow,map_sub,p,z,b]
  rw [transport,Cubic.jet,Cubic.jet,map_add,sm,OneStep.map_jet,map_sub,p,z,b,b]

end
end GLCJet.Cubic
