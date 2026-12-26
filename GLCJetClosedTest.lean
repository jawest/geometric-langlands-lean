import GLCJetClosedAbsolute

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
set_option synthInstance.maxHeartbeats 120000
local notation "sp" A:max => Spec (CommRingCat.of A)
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)
local notation "P" => Polynomial k
local notation "B" => Polynomial S

/-- On every affine test scheme the pair factors exactly when the equations vanish. -/
theorem factor_iff {A : Type u} [CommRing A] (r : B →+* A) :
    (∃ a : sp A ⟶ space k, a ≫ pairMap k = Spec.map (CommRingCat.ofHom r) ≫ ambient k b) ↔
    equations k b ≤ RingHom.ker r := by
  constructor
  · rintro ⟨a,h⟩
    have e := (cut_square k b).lift_snd a (Spec.map (CommRingCat.ofHom r)) h
    obtain ⟨φ,hφ⟩ := Spec.map_surjective ((cut_square k b).lift a (Spec.map (CommRingCat.ofHom r)) h)
    rw [← hφ,cut,← Spec.map_comp] at e
    have he : φ.hom.comp (out k b) = r :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    intro s hs
    rw [RingHom.mem_ker,← he,RingHom.comp_apply,out,Ideal.Quotient.eq_zero_iff_mem.mpr hs,
      map_zero]
  · intro h
    let φ := Ideal.Quotient.lift (equations k b) r (fun _ hs => h hs)
    refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ insertChart k b,?_⟩
    have e : φ.comp (out k b) = r := RingHom.ext fun _ => rfl
    rw [Category.assoc,on_ambient,← Category.assoc,cut,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,e]

section Test
local notation "C₀" => (MvPolynomial (Fin 3) ℚ ⧸ coneIdeal ℚ)

/-- Always use the line [1:2], but move the cone entry between opposite diagonal signs. -/
def sample (u : ℚ) : Polynomial C₀ →+* ℚ :=
  Polynomial.eval₂RingHom (readAt false u 3) 2

theorem sample_C (u : ℚ) (p : C₀) :
    sample u (Polynomial.C p) = readAt false u 3 p := Polynomial.eval₂_C _ _

theorem sample_X (u : ℚ) : sample u Polynomial.X = 2 := Polynomial.eval₂_X _ _

theorem sample_coordinates (u : ℚ) :
    sample u (Polynomial.C (eC ℚ)) = 3 ∧
    sample u (Polynomial.C (fC ℚ)) = -u^2*3 ∧
    sample u (Polynomial.C (hC ℚ)) = -2*u*3 := by
  simp only [sample_C,readAt_apply,chart,Bool.false_eq_true,if_false,north_e,north_f,north_h,
    map_mul,map_neg,map_pow,map_ofNat,subst_x,subst_t,and_self]

theorem sample_iff (u : ℚ) :
    (∃ a : sp ℚ ⟶ space ℚ, a ≫ pairMap ℚ =
      Spec.map (CommRingCat.ofHom (sample u)) ≫ ambient ℚ false) ↔ u = 2 := by
  rw [factor_iff,equations_iff,sample_C,sample_C,sample_C,sample_X]
  simp only [readAt_apply,chart_diag,primary,secondary,map_mul,map_neg,map_pow,subst_x,subst_t]
  constructor
  · intro h; linarith [h.1]
  · rintro rfl; norm_num

theorem signed_product :
    (∃ a : sp ℚ ⟶ space ℚ, a ≫ pairMap ℚ =
      Spec.map (CommRingCat.ofHom (sample 2)) ≫ ambient ℚ false) ∧
    ¬ (∃ a : sp ℚ ⟶ space ℚ, a ≫ pairMap ℚ =
      Spec.map (CommRingCat.ofHom (sample (-2))) ≫ ambient ℚ false) := by
  rw [sample_iff,sample_iff]
  norm_num

end Test

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
