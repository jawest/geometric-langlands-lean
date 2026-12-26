import GLCJetTriangleSplice

/-! Actual finite pair and triple quotients in two coordinates. -/
namespace GLCJet.Triangle
open OneVariable Rectangle Translation SecondDiagonal KaehlerDifferential Finset
open EtalePolynomialFaces (actualPair actualPairRestrict actualCocycle)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 230000
set_option Elab.async false
variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B] [Algebra ℚ B]
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]
variable {m : Type*} [Fintype m] [DecidableEq m] (U V : Matrix m m B)
local notation "dx" => axis k B 0
local notation "dy" => axis k B 1
local notation "x" => coordinate k B 0
local notation "y" => coordinate k B 1
local notation "L" => fun n => AlgHom.toRingHom (LocalChart.left k B n)
local notation "H" => fun n => AlgHom.toRingHom (LocalChart.right k B n)

def transport (n : ℕ) : Matrix m m (actualPair k B n) :=
  eval dx dy U V n ((L) n) ((H) n x - (L) n x) ((H) n y - (L) n y)

theorem cut {r n : ℕ} (h : r ≤ n) :
    (actualPairRestrict k B h).mapMatrix (transport k B U V n) = transport k B U V r := by
  let p := actualPairRestrict k B h
  have l : p.comp ((L) n) = (L) r := RingHom.ext fun _ => rfl
  have a (b : B) : p ((H) n b) = (H) r b := rfl
  have c (b : B) : p ((L) n b) = (L) r b := rfl
  let I := ideal k B
  let q := Ideal.Quotient.mk (I^(r+1))
  have hi : (Ideal.map q I)^(r+1) = ⊥ := by
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  have jump (b : B) : (H) r b - (L) r b ∈ Ideal.map q I := by
    have v := Ideal.mem_map_of_mem q (one_smul_sub_smul_one_mem_ideal k b)
    rw [map_sub] at v
    exact v
  rw [transport,map_eval,l,map_sub,map_sub,a,a,c,c]
  exact shorten dx dy U V _ hi h _ (jump x) (jump y)

theorem diagonal (n : ℕ) :
    (actualPairRestrict k B (Nat.zero_le n)).mapMatrix (transport k B U V n) = 1 := by
  rw [cut,transport,eval]
  have h0 : term dx dy U V 0 0 = 1 := rfl
  simp [h0]

theorem face (n : ℕ) (i j : Fin 3) :
    (TripleChart.edgeJet k B n i j).toRingHom.mapMatrix (transport k B U V n) =
      eval dx dy U V n (point k B n i)
        (point k B n j x - point k B n i x) (point k B n j y - point k B n i y) := by
  let a := (TripleChart.edgeJet k B n i j).toRingHom
  have l : a.comp ((L) n) = point k B n i :=
    RingHom.ext fun b => TripleChart.edgeJet_left k B n i j b
  have p (b : B) : a ((H) n b) = point k B n j b := TripleChart.edgeJet_right k B n i j b
  have q (b : B) : a ((L) n b) = point k B n i b := TripleChart.edgeJet_left k B n i j b
  rw [transport,map_eval,l,map_sub,map_sub,p,p,q,q]

theorem cocycle (flat : mixed dx dy U V = 0) (n : ℕ) :
    actualCocycle k B n (transport k B U V n) := by
  let I := Ideal.map (TripleChart.q k B n).toRingHom (totalIdeal k B)
  have hi : I^(n+1) = ⊥ := by
    change (Ideal.map (Ideal.Quotient.mk ((totalIdeal k B)^(n+1))) (totalIdeal k B))^(n+1) = ⊥
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  have jump (i j : Fin 3) (b : B) : point k B n j b - point k B n i b ∈ I := by
    have h : TripleChart.pointAt k B j b - TripleChart.pointAt k B i b ∈ totalIdeal k B := by
      change collapse k B _ = 0
      rw [map_sub,TripleChart.collapse_pointAt,TripleChart.collapse_pointAt,sub_self]
    have v := Ideal.mem_map_of_mem (TripleChart.q k B n).toRingHom h
    rw [map_sub] at v
    exact v
  have base (r : k) : point k B n 0 (algebraMap k B r) = point k B n 1 (algebraMap k B r) :=
    (((TripleChart.q k B n).comp (TripleChart.pointAt k B 0)).commutes r).trans
      (((TripleChart.q k B n).comp (TripleChart.pointAt k B 1)).commutes r).symm
  have add (b : B) : point k B n 1 b - point k B n 0 b + (point k B n 2 b - point k B n 1 b) =
      point k B n 2 b - point k B n 0 b := by abel
  rw [actualCocycle,face,face,face,
    compose k B U V flat I n hi _ _ base (jump 0 1) (jump 1 2 x) (jump 1 2 y),add,add]

end
end GLCJet.Triangle
