import GLCJetMultiCut

/-! Left coefficients move to the starting point of each edge.
In particular the 12 edge has left coordinates X+s. -/
namespace GLCJet.MultiParts
open MvPolynomial TripleCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1600
set_option maxRecDepth 2800

variable (k : Type u) [CommRing k] (σ : Type v)
local notation "B" => A k σ
local notation "J" => LocalChart.Jets k B
local notation "L" => LocalChart.left k B
local notation "R" => LocalChart.right k B
local notation "E" => TripleChart.edgeJet k B
local notation "F" => jetEquiv k σ
local notation "π" n => Ideal.Quotient.mk ((variableIdeal k σ) ^ (n+1))

local instance triple (n : ℕ) : CommRing (TripleChart.Jets k B n) := tripleJetRing k σ n

def pointValue (r : Fin 3) (f : B) : D k σ :=
  Fin.cases (C f) (Fin.cases (right1 k σ f) (fun _ => right2 k σ f)) r

theorem point_value (n : ℕ) (r : Fin 3) (f : B) :
    F n (TripleChart.q k B n (TripleChart.pointAt k B r f)) = (π n) (pointValue k σ r f) := by
  fin_cases r
  · exact congrArg (π n) (eval_point0 k σ f)
  · exact congrArg (π n) (eval_point1 k σ f)
  · exact congrArg (π n) (eval_point2 k σ f)

theorem edge_left (n : ℕ) (r s : Fin 3) (f : B) :
    F n (E n r s (L n f)) = (π n) (pointValue k σ r f) := by
  rw [TripleChart.edgeJet_left,point_value]

theorem edge_right (n : ℕ) (r s : Fin 3) (f : B) :
    F n (E n r s (R n f)) = (π n) (pointValue k σ s f) := by
  rw [TripleChart.edgeJet_right,point_value]

theorem face (n : ℕ) (r s : Fin 3) (b : B) (d : σ →₀ ℕ) :
    F n (E n r s (b • word k σ n d)) =
      (π n) (pointValue k σ r b *
        d.prod fun i m => (pointValue k σ s (X i) - pointValue k σ r (X i)) ^ m) := by
  have hb : b • word k σ n d = L n b * word k σ n d := Algebra.smul_def b _
  rw [hb]
  simp only [word,Finsupp.prod,delta,map_mul,map_prod,map_pow,map_sub,edge_left,edge_right]

theorem edge_word (n : ℕ) (r s : Fin 3) (d : σ →₀ ℕ) (v : σ → D k σ)
    (h : ∀ i, F n (E n r s (delta k σ n i)) = (π n) (v i)) :
    F n (E n r s (word k σ n d)) = (π n) (d.prod fun i m => v i ^ m) := by
  simp only [word,Finsupp.prod,map_prod,map_pow,h]

theorem face01 (n : ℕ) (d : σ →₀ ℕ) :
    F n (E n 0 1 (word k σ n d)) =
      (π n) (monomial (d.mapDomain Sum.inl) 1) := by
  rw [← rename_monomial Sum.inl d,monomial_eq,map_one,one_mul,map_finsuppProd]
  simp only [map_pow,rename_X]
  apply edge_word k σ n 0 1 d (fun i => X (Sum.inl i))
  intro i
  rw [delta,LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
  exact read01 k σ n i

theorem face12 (n : ℕ) (d : σ →₀ ℕ) :
    F n (E n 1 2 (word k σ n d)) =
      (π n) (monomial (d.mapDomain Sum.inr) 1) := by
  rw [← rename_monomial Sum.inr d,monomial_eq,map_one,one_mul,map_finsuppProd]
  simp only [map_pow,rename_X]
  apply edge_word k σ n 1 2 d (fun i => X (Sum.inr i))
  intro i
  rw [delta,LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
  exact read12 k σ n i

theorem face02 (n : ℕ) (d : σ →₀ ℕ) :
    F n (E n 0 2 (word k σ n d)) =
      (π n) (d.prod fun i m => (X (Sum.inl i) + X (Sum.inr i)) ^ m) := by
  apply edge_word k σ n 0 2 d (fun i => X (Sum.inl i) + X (Sum.inr i))
  intro i
  rw [delta,LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
  exact read02 k σ n i

def cutThree {m n : ℕ} (h : n ≤ m) :
    TripleChart.Jets k B m →+* TripleChart.Jets k B n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := SecondDiagonal.totalIdeal k B)
    (Nat.succ_le_succ h))

theorem cut_edge {m n : ℕ} (h : n ≤ m) (r s : Fin 3) (z : J m) :
    cutThree k σ h (E m r s z) = E n r s (cut k σ h z) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

end
end GLCJet.MultiParts
