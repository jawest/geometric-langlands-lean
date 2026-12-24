import GLCTripleJetsLocalEquiv
import Mathlib.Tactic.FinCases

open Algebra TensorProduct GLCJet.SecondDiagonal
namespace GLCJet.TripleChart
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ) (s : A)

def pointAt (i : Fin 3) : A →ₐ[k] Three k A :=
  Fin.cases (point0 k A) (Fin.cases (point1 k A) (fun _ => point2 k A)) i

theorem collapse_pointAt (i : Fin 3) (a : A) :
    collapse k A (pointAt k A i a) = a := by
  fin_cases i
  · exact collapse_point0 k A a
  · exact collapse_point1 k A a
  · exact collapse_point2 k A a

def edge (i j : Fin 3) : Two k A →ₐ[k] Three k A :=
  twoMap k A (pointAt k A i) (pointAt k A j)

theorem edge_collapse (i j : Fin 3) :
    (collapse k A).comp (edge k A i j) = Algebra.TensorProduct.lmul' (S := A) k := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change collapse k A (twoMap k A (pointAt k A i) (pointAt k A j) (a ⊗ₜ[k] b)) = a*b
  rw [twoMap_tmul, map_mul, collapse_pointAt, collapse_pointAt]

theorem edge_ideal (i j : Fin 3) :
    Ideal.map (edge k A i j).toRingHom (LocalChart.ideal k A) ≤ totalIdeal k A := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a h
  change (collapse k A) (edge k A i j a) = 0
  change Algebra.TensorProduct.lmul' (S := A) k a = 0 at h
  rwa [← AlgHom.comp_apply, edge_collapse]

def edgeJet (i j : Fin 3) : LocalChart.Jets k A n →ₐ[k] Jets k A n :=
  Ideal.quotientMapₐ (I := LocalChart.ideal k A ^ (n+1)) (totalIdeal k A ^ (n+1))
    (edge k A i j) <| Ideal.map_le_iff_le_comap.mp <| by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (edge_ideal k A i j) _

theorem edgeJet_q (i j : Fin 3) (a : Two k A) :
    edgeJet k A n i j (LocalChart.q k A n a) = q k A n (edge k A i j a) := rfl

theorem edgeJet_left (i j : Fin 3) (a : A) :
    edgeJet k A n i j (LocalChart.left k A n a) = q k A n (pointAt k A i a) := by
  change edgeJet k A n i j (LocalChart.q k A n (a ⊗ₜ[k] (1 : A))) = _
  rw [edgeJet_q, edge, twoMap_tmul, map_one, mul_one]

theorem edgeJet_right (i j : Fin 3) (a : A) :
    edgeJet k A n i j (LocalChart.right k A n a) = q k A n (pointAt k A j a) := by
  change edgeJet k A n i j (LocalChart.q k A n ((1 : A) ⊗ₜ[k] a)) = _
  rw [edgeJet_q, edge, twoMap_tmul, map_one, one_mul]

theorem edgeJet_inverts (i j : Fin 3) :
    IsUnit (source k A n s (edgeJet k A n i j (LocalChart.left k A n s))) := by
  rw [edgeJet_left]
  fin_cases i
  · exact unit0 k A n s
  · exact unit1 k A n s
  · exact unit2 k A n s

def edgeLoc (i j : Fin 3) : LocalChart.LeftLoc k A n s →+* Loc k A n s :=
  IsLocalization.Away.lift (LocalChart.left k A n s)
    (g := ((source k A n s).comp (edgeJet k A n i j)).toRingHom) (edgeJet_inverts k A n s i j)

theorem edgeLoc_source (i j : Fin 3) (a : LocalChart.Jets k A n) :
    edgeLoc k A n s i j (LocalChart.onSource k A n s a) = source k A n s (edgeJet k A n i j a) :=
  IsLocalization.Away.lift_eq (LocalChart.left k A n s) (edgeJet_inverts k A n s i j) a

theorem forward_pointAt (i : Fin 3) (a : A) :
    forward k A n s (source k A n s (q k A n (pointAt k A i a))) =
      q k (Base A s) n (pointAt k (Base A s) i (base k A s a)) := by
  rw [forward_source]
  fin_cases i
  · exact toJets_0 k A n s a
  · exact toJets_1 k A n s a
  · exact toJets_2 k A n s a

/-- The two- and three-point localization comparisons commute with
each directed edge map, including the three simplex faces. -/
theorem localization_face (i j : Fin 3) :
    (localizationEquiv k A n s).toRingHom.comp (edgeLoc k A n s i j) =
      (edgeJet k (Base A s) n i j).toRingHom.comp (LocalChart.localizationEquiv k A n s).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (LocalChart.left k A n s))
  apply LocalChart.jet_hom_ext k A n
  · intro a
    change forward k A n s (edgeLoc k A n s i j (LocalChart.onSource k A n s (LocalChart.left k A n a))) =
      edgeJet k (Base A s) n i j (LocalChart.forward k A n s (LocalChart.onSource k A n s (LocalChart.left k A n a)))
    rw [edgeLoc_source, edgeJet_left, forward_pointAt, LocalChart.forward_source,
      LocalChart.toBaseJets_left, edgeJet_left]
    rfl
  · intro a
    change forward k A n s (edgeLoc k A n s i j (LocalChart.onSource k A n s (LocalChart.right k A n a))) =
      edgeJet k (Base A s) n i j (LocalChart.forward k A n s (LocalChart.onSource k A n s (LocalChart.right k A n a)))
    rw [edgeLoc_source, edgeJet_right, forward_pointAt, LocalChart.forward_source,
      LocalChart.toBaseJets_right, edgeJet_right]
    rfl

end
end GLCJet.TripleChart
