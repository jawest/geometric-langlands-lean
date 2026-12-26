import GLCJetWeylLaws
namespace GLCJet.PolynomialLine.Action.Laws
open GLCPolynomialWeyl Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1400
attribute [local instance] instFormallyEtaleB

def changeVar : B ≃ₐ[ℚ] Polynomial ℚ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (fun _ => Polynomial.X)) (Polynomial.aeval x)
    (by apply Polynomial.algHom_ext
        simp [x])
    (by apply MvPolynomial.algHom_ext
        intro i
        rw [Subsingleton.elim i 0]
        simp [x])

theorem change_x : changeVar x = Polynomial.X :=
  MvPolynomial.aeval_X (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ)) 0

theorem change_D (b : B) :
    changeVar (MvPolynomial.pderiv 0 b) = Polynomial.derivative (changeVar b) := by
  induction b using MvPolynomial.induction_on with
  | C c =>
    have hc : changeVar (MvPolynomial.C c) = Polynomial.C c :=
      MvPolynomial.aeval_C (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ)) c
    simp [hc]
  | add b c hb hc => rw [map_add,map_add,hb,hc,map_add,map_add]
  | mul_X b i hb =>
    rw [Subsingleton.elim i 0,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X_self,
      map_add,map_mul,map_mul,map_one,hb,map_mul,Polynomial.derivative_mul,← show x =
        MvPolynomial.X 0 from rfl,change_x,Polynomial.derivative_X]

def conjugate : Module.End ℚ B ≃ₐ[ℚ] Operator ℚ :=
  LinearEquiv.algConj ℚ changeVar.toLinearEquiv

theorem apply_conj (F : Module.End ℚ B) (f : B) :
    conjugate F (changeVar f) = changeVar (F f) := by
  change changeVar (F (changeVar.symm (changeVar f))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem conj_mult (b : B) :
    conjugate (Action.mult b) = GLCPolynomialWeyl.mult ℚ (changeVar b) := by
  apply LinearMap.ext
  intro p
  obtain ⟨f,rfl⟩ := changeVar.surjective p
  rw [apply_conj,mult_apply,← map_mul]
  rfl

theorem conj_rep : conjugate.toAlgHom.comp (rep 0) = ordinary ℚ := by
  apply GLCPolynomialWeyl.hom_ext
  · rw [AlgHom.comp_apply,rep_X,AlgEquiv.coe_algHom,conj_mult,change_x,ordinary_X]
  · rw [AlgHom.comp_apply,rep_D,AlgEquiv.coe_algHom]
    apply LinearMap.ext
    intro p
    obtain ⟨f,rfl⟩ := changeVar.surjective p
    rw [apply_conj,op_apply,zero_mul,add_zero,change_D,ordinary_D]

theorem faithful : Function.Injective (rep 0) := by
  intro u v h
  apply ordinary_injective ℚ
  rw [← conj_rep,AlgHom.comp_apply,AlgHom.comp_apply,h]

/-- The rational polynomial specialization of the recursive order condition
in DerivedGeometry/DifferentialOperator.lean, lines 41–43. -/
def Order : ℕ → Module.End ℚ B → Prop
  | 0, F => ∀ a f : B, F (a*f) = a * F f
  | n+1, F => ∀ a : B, Order n (F * Action.mult a - Action.mult a * F)

theorem order_iff (n : ℕ) (F : Module.End ℚ B) :
    Order n F ↔ conjugate F ∈ orderLe ℚ n := by
  induction n generalizing F with
  | zero =>
    rw [Order,order_zero,changeVar.surjective.forall]
    apply forall_congr'
    intro a
    rw [comm_apply,← conj_mult,← map_mul,← map_mul,← map_sub,map_eq_zero_iff _ conjugate.injective,
      sub_eq_zero,LinearMap.ext_iff]
    rfl
  | succ n ih =>
    rw [Order,order_succ,changeVar.surjective.forall]
    apply forall_congr'
    intro a
    rw [ih,map_sub,map_mul,map_mul,conj_mult,comm_apply]

/-- The concrete range is exactly all finite commutator-order operators. -/
theorem in_range (F : Module.End ℚ B) :
    F ∈ (rep 0).range ↔ ∃ n, Order n F := by
  constructor
  · rintro ⟨w,rfl⟩
    have h : conjugate (rep 0 w) = ordinary ℚ w := DFunLike.congr_fun conj_rep w
    obtain ⟨n,hn⟩ := ordinary_mem ℚ w
    exact ⟨n, (order_iff n _).mpr (h.symm ▸ hn)⟩
  · rintro ⟨n,hn⟩
    obtain ⟨w,_,hw⟩ := filtered_surjective ℚ n _ ((order_iff n F).mp hn)
    refine ⟨w,conjugate.injective ?_⟩
    exact (show conjugate (rep 0 w) = ordinary ℚ w from DFunLike.congr_fun conj_rep w).trans hw

end
end GLCJet.PolynomialLine.Action.Laws
