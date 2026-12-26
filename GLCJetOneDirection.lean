import GLCJetOneStep
import GLCFirstJetsSplit
import GLCEtaleMatrixUniqueness

/-! A one-direction order-two transport criterion on actual principal parts. -/
namespace GLCJet.OneStep
open SecondDiagonal EtalePolynomialFaces KaehlerDifferential
noncomputable section
universe u w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
variable {m : Type w} [Fintype m] [DecidableEq m]
local notation "L" => AlgHom.toRingHom (LocalChart.left k A 2)
local notation "R" => AlgHom.toRingHom (LocalChart.right k A 2)
local notation "T" => TripleChart.Jets k A 2

def transport (x : A) (U Q : Matrix m m A) : Matrix m m (actualPair k A 2) :=
  jet (R x - L x) ((L).mapMatrix U) ((L).mapMatrix Q)

theorem invertible (x : A) (U Q : Matrix m m A) : IsUnit (transport k A x U Q) := by
  let I := ideal k A
  let f := Ideal.Quotient.mk (I^3)
  have hi : (Ideal.map f I)^3 ≤ ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  apply unit (Ideal.map f I) hi
  have h := Ideal.mem_map_of_mem f (one_smul_sub_smul_one_mem_ideal k x)
  rw [map_sub] at h
  exact h

theorem normalized (x : A) (U Q : Matrix m m A) :
    (actualPairRestrict k A (Nat.zero_le 2)).mapMatrix (transport k A x U Q) = 1 := by
  let f := actualPairRestrict k A (Nat.zero_le 2)
  have e : f (R x) = f (L x) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [Nat.zero_add,pow_one]
    exact one_smul_sub_smul_one_mem_ideal k x
  rw [transport,map_jet,map_sub,e,sub_self,jet,zero_smul,zero_pow (by decide : 2 ≠ 0),
    zero_smul,add_zero,add_zero]

theorem first_jet (x : A) (U Q : Matrix m m A) :
    (actualPairRestrict k A (show 1 ≤ 2 by decide)).mapMatrix (transport k A x U Q) =
    1 + Diagonal.cotangentInclusion k A (D k A x) • (Diagonal.left k A).mapMatrix U := by
  rw [transport,map_jet,map_sub]
  change jet (Diagonal.right k A x - Diagonal.left k A x) ((Diagonal.left k A).mapMatrix U)
    ((Diagonal.left k A).mapMatrix Q) = _
  rw [Diagonal.right_sub_left,jet,sq (Diagonal.cotangentInclusion k A (D k A x)),Diagonal.cotangent_mul,zero_smul,add_zero]

def point (i : Fin 3) : A →+* T := ((TripleChart.q k A 2).comp
  (TripleChart.pointAt k A i)).toRingHom

def positive : Ideal T := Ideal.map (TripleChart.q k A 2).toRingHom (totalIdeal k A)

theorem cube : positive k A ^ 3 ≤ ⊥ := by
  change Ideal.map (Ideal.Quotient.mk (totalIdeal k A ^ 3)) (totalIdeal k A) ^ 3 ≤ ⊥
  rw [← Ideal.map_pow,Ideal.map_quotient_self]

theorem jump (i j : Fin 3) (x : A) : point k A j x - point k A i x ∈ positive k A := by
  have h : TripleChart.pointAt k A j x - TripleChart.pointAt k A i x ∈ totalIdeal k A := by
    change collapse k A _ = 0
    rw [map_sub,TripleChart.collapse_pointAt,TripleChart.collapse_pointAt,sub_self]
  have v := Ideal.mem_map_of_mem (TripleChart.q k A 2).toRingHom h
  rw [map_sub] at v
  exact v

/-- Translate a first-jet Taylor equality into an order-two error on edge 01. -/
theorem error_mem (x a b : A)
    (h : Diagonal.right k A a - Diagonal.left k A a -
      (Diagonal.right k A x - Diagonal.left k A x) * Diagonal.left k A b = 0) :
    point k A 1 a - point k A 0 a -
      (point k A 1 x - point k A 0 x) * point k A 0 b ∈ positive k A ^ 2 := by
  let e := (TripleChart.edge k A 0 1).toRingHom
  let q := (TripleChart.q k A 2).toRingHom
  let f := q.comp e
  have hf : Ideal.map f (LocalChart.ideal k A) ≤ positive k A := by
    rw [show f = q.comp e from rfl,← Ideal.map_map]
    exact Ideal.map_mono (TripleChart.edge_ideal k A 0 1)
  let r := LocalChart.upper k A
  let l := LocalChart.lower k A
  have v : r a - l a - (r x - l x) * l b ∈ LocalChart.ideal k A ^ 2 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_sub,map_mul,map_sub]
    exact h
  have t := Ideal.mem_map_of_mem f v
  rw [Ideal.map_pow] at t
  have p (y : A) : f (r y) = point k A 1 y := TripleChart.edgeJet_right k A 2 0 1 y
  have s (y : A) : f (l y) = point k A 0 y := TripleChart.edgeJet_left k A 2 0 1 y
  rw [map_sub,map_sub,map_mul,map_sub,p,p,s,s,s] at t
  exact Ideal.pow_right_mono hf 2 t

theorem edge (i j : Fin 3) (x : A) (U Q : Matrix m m A) :
    (TripleChart.edgeJet k A 2 i j).toRingHom.mapMatrix (transport k A x U Q) =
    jet (point k A j x - point k A i x)
      ((point k A i).mapMatrix U) ((point k A i).mapMatrix Q) := by
  let f := (TripleChart.edgeJet k A 2 i j).toRingHom
  have p : f (R x) = point k A j x := TripleChart.edgeJet_right k A 2 i j x
  have s : f (L x) = point k A i x := TripleChart.edgeJet_left k A 2 i j x
  have b (M : Matrix m m A) : f.mapMatrix ((L).mapMatrix M) = (point k A i).mapMatrix M :=
    Matrix.ext fun a c => TripleChart.edgeJet_left k A 2 i j (M a c)
  rw [transport,map_jet,map_sub,p,s,b,b]

theorem cocycle (x : A) (U Q W : Matrix m m A)
    (h : ∀ i j, Diagonal.right k A (U i j) - Diagonal.left k A (U i j) -
      (Diagonal.right k A x - Diagonal.left k A x) * Diagonal.left k A (W i j) = 0)
    (hq : Q + Q = W + U*U) :
    actualCocycle k A 2 (transport k A x U Q) := by
  have e := congrArg (point k A 0).mapMatrix hq
  rw [map_add,map_add,map_mul] at e
  rw [actualCocycle,edge,edge,edge,
    compose (positive k A) (cube k A) (jump k A 0 1 x) (jump k A 1 2 x)
      ((point k A 0).mapMatrix U) ((point k A 1).mapMatrix U)
      ((point k A 0).mapMatrix Q) ((point k A 1).mapMatrix Q)
      ((point k A 0).mapMatrix W) (fun i j => error_mem k A x _ _ (h i j))
      (fun i j => jump k A 0 1 (Q i j)) e]
  rw [show point k A 1 x - point k A 0 x + (point k A 2 x - point k A 1 x) =
      point k A 2 x - point k A 0 x by abel]

end
end GLCJet.OneStep
