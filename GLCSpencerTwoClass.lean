import GLCSpencerTwoRepresentative

/-! Both matrix cycle quotients detect the Laurent overlap correction. The off-diagonal example has zero trace. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open GLC1.ProjectiveLine MatCup Cech
variable (k : Type u) [Field k] (b : Bool)

def cycle (a : Mat k) : Cycles k b :=
  ⟨⟨compareTotal k (witness k a), (source_iff k b _).mpr fun _ => by
    rw [logarithm,based_log]⟩, LinearMap.mem_ker.mpr (Subtype.ext (by
      change d k (compareTotal k (witness k a)) = 0
      rw [← comparison_d,witness_closed,map_zero]))⟩

def image (a : Mat k) := classOf k b (cycle k b a)

theorem modes (a : Mat k) : (classify k b (image k b a)).val = MatCup.pole k a := by
  change coeff k (compareTotal k (witness k a)) = _
  rw [logarithm,logMatrix,coeff_include]

theorem ordinary (a : Mat k) : unframed k (image k false a) = MatCup.pole k a :=
  modes k false a

theorem matrix_residue (a : Mat k) : framed k (image k true a) = a :=
  (congrArg (MatCup.residue k) (modes k true a)).trans (residue_pole k a)

theorem class_action (g : GLtwo k) (a : Mat k) :
    actClass k b g (image k b a) = image k b (g.val * a * g.inv) := by
  apply (classify k b).injective
  apply Subtype.ext
  have h : act k g (MatCup.pole k a) = MatCup.pole k (g.val * a * g.inv) := by
    rw [act_modes,const_pole,pole_const]
  have he := (classify k b).apply_symm_apply (actTarget k b g (classify k b (image k b a)))
  exact (congrArg (fun x : target k b => x.val) he).trans
    ((congrArg (act k g) (modes k b a)).trans (h.trans (modes k b _).symm))

theorem detects (a : Mat k) (ha : a ≠ 0) : image k b a ≠ 0 := by
  intro h
  have z := (congrArg (classify k b) h).trans (map_zero (classify k b))
  have p : MatCup.pole k a = 0 :=
    (modes k b a).symm.trans (congrArg (fun y : target k b => y.val) z)
  exact ha ((residue_pole k a).symm.trans ((congrArg (MatCup.residue k) p).trans (map_zero _)))

theorem not_boundary (a : Mat k) (ha : a ≠ 0) (x : Total k) :
    D k x ≠ witness k a := by
  intro h
  have e := coeff_d k (compareTotal k x)
  rw [← comparison_d,h,logarithm,logMatrix,coeff_include] at e
  exact ha ((residue_pole k a).symm.trans
    ((congrArg (MatCup.residue k) e).trans (map_zero _)))

theorem off_diagonal :
    (framed ℚ (image ℚ true upper)) 0 1 = 1 ∧
    (framed ℚ (image ℚ true upper)).trace = 0 ∧
    image ℚ true upper ≠ 0 ∧ image ℚ false upper ≠ 0 := by
  have h : upper ≠ 0 := fun e => one_ne_zero (congrArg (fun x : Mat ℚ => x 0 1) e : (1 : ℚ) = 0)
  rw [matrix_residue,Matrix.trace_fin_two]
  exact ⟨rfl,zero_add _,detects ℚ true upper h,detects ℚ false upper h⟩

theorem doubles :
    framed ℚ (actClass ℚ true dilation (image ℚ true upper)) 0 1 = 2 := by
  rw [framed_act,matrix_residue]
  change (!![(2 : ℚ),0;0,1] * upper * !![1/2,0;0,1] : Mat ℚ) 0 1 = _
  rw [upper,Matrix.mul_fin_two,Matrix.mul_fin_two]
  norm_num

end
end GLCSpencer.Two
