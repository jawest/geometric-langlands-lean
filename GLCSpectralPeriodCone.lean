import GLCSpectralFirstCell

/-!
# The cone of the degree-two self-map retracts onto A[1]

Cone coordinates are (y,x) in P[2] ⊕ P[1]. The differential is
(dy + step x, −dx) and ε acts by (εy, −εx). The ε correction to the
projection compensates for the differential of the graded section.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable (k : Type u) [Field k]

abbrev periodCone := dgCone (periodMap k)

abbrev firstShift := translated 1 (regular k)

theorem period_d (y x : P k) :
    (periodCone k).M.diff (y,x) = (d k y + step k x,-d k x) := rfl

theorem period_act (y x : P k) :
    (periodCone k).M.act (y,x) = ((ε : k[ε]) • y,-((ε : k[ε]) • x)) := rfl

theorem firstShift_act (a : k[ε]) : (firstShift k).M.act a = -(ε*a) := by
  change sign k 1 • (ε*a) = _
  simp [sign]

theorem firstShift_d (a : k[ε]) : (firstShift k).M.diff a = 0 := by
  change sign k 1 • (0 : k[ε]) = _
  rw [smul_zero]

def kernelLeg : firstShift k ⟶ periodCone k :=
  ⟨(0 : k[ε] →ₗ[k] P k).prod (firstIn k).val, by
    refine ⟨fun j x hx => ⟨Submodule.zero_mem _, (firstIn k).property.1 _ _ hx⟩,?_,?_⟩
    · intro a
      change (0,(firstIn k).val ((firstShift k).M.act a)) =
        (periodCone k).M.act (0,(firstIn k).val a)
      rw [firstShift_act,map_neg,period_act,smul_zero]
      exact Prod.ext rfl (congrArg Neg.neg ((firstIn k).property.2.1 a))
    · intro a
      change (0,(firstIn k).val ((firstShift k).M.diff a)) =
        (periodCone k).M.diff (0,(firstIn k).val a)
      have h : d k ((firstIn k).val a) = 0 :=
        ((firstIn k).property.2.2 a).symm.trans (map_zero _)
      rw [firstShift_d,map_zero,period_d,map_zero,step_first,h,add_zero,neg_zero]⟩

def kernelRead : periodCone k ⟶ firstShift k :=
  ⟨{ toFun := fun p => p.2 0 + ε * p.1 0
     map_add' := by intro x y; simp [mul_add]; abel
     map_smul' := by intro a x; simp [smul_add] }, by
    refine ⟨?_,?_,?_⟩
    · rintro j ⟨y,x⟩ ⟨hy,hx⟩
      change x 0 + ε * y 0 ∈ part k (j+1)
      have h₁ : x 0 ∈ part k (j+1) := by simpa using hx 0
      have h₂ : y 0 ∈ part k (j+2) := by simpa using hy 0
      refine Submodule.add_mem _ h₁ ?_
      simpa [show -1+(j+2) = j+1 by omega] using graded_mul k (generators k).2.1 h₂
    · rintro ⟨y,x⟩
      rw [firstShift_act,period_act]
      change -((ε : k[ε]) * x 0) + ε * (ε * y 0) = -(ε * (x 0 + ε * y 0))
      simp [mul_add,← mul_assoc]
    · rintro ⟨y,x⟩
      rw [firstShift_d,period_d]
      change -(ε*x 1) + ε*(ε*y 1 + x 1) = 0
      simp [mul_add,← mul_assoc]⟩

theorem kernelRead_apply (y x : P k) :
    (kernelRead k).val (y,x) = x 0 + ε*y 0 := rfl

theorem kernel_retract : kernelLeg k ≫ kernelRead k = 𝟙 (firstShift k) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  change ((firstIn k).val a) 0 + ε * (0 : k[ε]) = a
  rw [firstIn_apply,Finsupp.single_eq_same,mul_zero,add_zero]

def periodHomotopy : (periodCone k).V →ₗ[k] (periodCone k).V :=
  (0 : P k × P k →ₗ[k] P k).prod ((insertZero k).comp (LinearMap.fst k _ _))

theorem period_ht (y x : P k) :
    (periodCone k).M.diff (periodHomotopy k (y,x)) +
      periodHomotopy k ((periodCone k).M.diff (y,x)) =
        (y,x) - (kernelLeg k).val ((kernelRead k).val (y,x)) := by
  change (d k 0 + step k (insertZero k y), -d k (insertZero k y)) +
    (0,insertZero k (d k y + step k x)) =
    (y,x) - (0,(firstIn k).val (x 0 + ε*y 0))
  rw [map_zero,zero_add,step_insert,map_add,insert_step,map_add,← insert_defect]
  apply Prod.ext
  · simp
  · change -d k (insertZero k y) + (insertZero k (d k y) + (x - (firstIn k).val (x 0))) = _
    simp only [Prod.fst_sub, Prod.snd_sub]
    abel

theorem period_deformation :
    DGht (𝟙 (periodCone k)) (kernelRead k ≫ kernelLeg k) := by
  refine ⟨periodHomotopy k, ?_, ?_, ?_⟩
  · rintro j ⟨y,x⟩ ⟨hy,_⟩
    refine ⟨Submodule.zero_mem _,?_⟩
    change insertZero k y ∈ piece k (j-1+1)
    rw [sub_add_cancel]
    exact insert_degree k j y hy
  · rintro ⟨y,x⟩
    change (0,insertZero k ((ε : k[ε]) • y)) =
      -((ε : k[ε]) • (0 : P k),-((ε : k[ε]) • insertZero k y))
    rw [insert_eps,smul_zero,Prod.neg_mk,neg_zero,neg_neg]
  · exact fun p => period_ht k p.1 p.2

theorem kernelLeg_qis : qis k (kernelLeg k) := by
  constructor
  · intro j p hp dp
    obtain ⟨h,hd,_,he⟩ := period_deformation k
    refine ⟨(kernelRead k).val p,(kernelRead k).property.1 _ _ hp,firstShift_d k _,
      h p,hd _ _ hp,?_⟩
    have e := he p
    rw [dp,map_zero,add_zero] at e
    exact eq_sub_iff_add_eq.mp e
  · rintro j a _ _ ⟨p,hp,dp⟩
    refine ⟨(kernelRead k).val p,(kernelRead k).property.1 _ _ hp,?_⟩
    rw [← (kernelRead k).property.2.2,dp]
    exact DFunLike.congr_fun (congrArg Subtype.val (kernel_retract k)) a

universe v w
variable {D : Type v} [Category.{w} D]

def periodConeIso (L : DG k ⥤ D) [L.IsLocalization (qis k)] :
    L.obj (firstShift k) ≅ L.obj (periodCone k) where
  hom := L.map (kernelLeg k)
  inv := L.map (kernelRead k)
  hom_inv_id := by rw [← L.map_comp,kernel_retract,L.map_id]
  inv_hom_id := by rw [← L.map_comp,← map_ht L _ _ (period_deformation k),L.map_id]

end
end GLCSpectral
