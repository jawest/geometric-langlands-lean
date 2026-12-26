import GLCJetMomentExt

/-! Scheme-theoretic inverse images of the vertex and the two basic opens. -/
namespace GLCJet.LineSlTwo.Gr.Moment
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)

def vertex : Ideal S := Ideal.span {eC k, fC k, hC k}
def zeroSection : Ideal T := Ideal.span {t k}

omit [CharZero k] in
theorem vertex_le (I : Ideal S) :
    vertex k ≤ I ↔ eC k ∈ I ∧ fC k ∈ I ∧ hC k ∈ I := by
  simp [vertex,Ideal.span_insert,Ideal.span_singleton_le_iff_mem]

omit [CharZero k] in
theorem off_vertex (I : Ideal S) (hi : I.IsPrime) :
    ¬ vertex k ≤ I ↔ eC k ∉ I ∨ fC k ∉ I := by
  rw [vertex_le]
  have hh (he : eC k ∈ I) : hC k ∈ I := by
    apply hi.mem_of_pow_mem 2
    rw [eq_neg_of_add_eq_zero_left (equation k)]
    exact I.neg_mem (I.mul_mem_left _ he)
  tauto

omit [CharZero k] in
theorem zero_mem (a : T) : a * t k ∈ zeroSection k :=
  Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

theorem vertex_pull (b : Bool) :
    Ideal.map (chart k b) (vertex k) = zeroSection k := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap,vertex_le]
    simp only [Ideal.mem_comap]
    have ht : t k ∈ zeroSection k := Ideal.subset_span (Set.mem_singleton _)
    cases b
    · simp only [chart,Bool.false_eq_true,if_false,north_e,north_f,north_h]
      exact ⟨ht,zero_mem k _,zero_mem k _⟩
    · simp only [chart,if_true,south_e,south_f,south_h]
      exact ⟨zero_mem k _,ht,zero_mem k _⟩
  · rw [zeroSection,Ideal.span_singleton_le_iff_mem,← primary k b]
    apply Ideal.mem_map_of_mem
    apply Ideal.subset_span
    cases b <;> simp [pivot]

/-- On the other chart the inverse image of the pivot open lies over the overlap. -/
theorem opposite_open (b : Bool) (I : Ideal T) (hi : I.IsPrime) :
    chart k b (pivot k (!b)) ∉ I ↔ x k ∉ I ∧ t k ∉ I := by
  rw [secondary,hi.mul_mem_iff_mem_or_mem,I.neg_mem_iff,hi.pow_mem_iff_mem 2 (by decide),
    not_or]

end
end GLCJet.LineSlTwo.Gr.Moment
