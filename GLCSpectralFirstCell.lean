import GLCSpectralReplacement

/-!
# The degree-two augmentation self-map has free kernel

Use the existing even shift P[2] with unchanged differential and ε
action. Dropping the first coefficient represents the degree-two
generator. Inserting zero in front splits the underlying graded map.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable (k : Type u) [Field k]

def periodMap : resolved k ⟶ evenObj 1 (resolved k) :=
  ⟨step k, by
    refine ⟨fun j x hx => ?_, step_scalar k ε, fun x => step_scalar k ε (step k x)⟩
    change step k x ∈ piece k (j+2*1)
    rw [mul_one]
    exact step_degree k hx⟩

theorem period_represents : (periodMap k).val = (shiftCycle k).val ∧
    cl k (shiftCycle k) = generator k := ⟨rfl,rfl⟩

def firstIn : regular k ⟶ resolved k :=
  ⟨Finsupp.lsingle 0, by
    constructor
    · intro j a ha n
      cases n with
      | zero => simpa using ha
      | succ n =>
        rw [Finsupp.lsingle_apply, Finsupp.single_eq_of_ne (by omega)]
        exact Submodule.zero_mem _
    · constructor
      · intro a
        change Finsupp.single 0 (ε * a) = (ε : k[ε]) • Finsupp.single 0 a
        rw [Finsupp.smul_single]
        rfl
      · intro a
        change Finsupp.single 0 (0 : k[ε]) = d k (Finsupp.single 0 a)
        apply Finsupp.ext
        intro n
        simp [d_apply,Finsupp.single_apply]⟩

theorem firstIn_apply (a : k[ε]) : (firstIn k).val a = Finsupp.single 0 a := rfl

theorem firstIn_injective : Function.Injective (firstIn k).val := by
  intro a b e
  rw [firstIn_apply,firstIn_apply] at e
  simpa using DFunLike.congr_fun e 0

theorem step_first (a : k[ε]) : step k ((firstIn k).val a) = 0 := by
  rw [firstIn_apply]
  apply Finsupp.ext
  intro n
  simp [step_apply,Finsupp.single_apply]

theorem first_of_step_zero (x : P k) (h : step k x = 0) :
    (firstIn k).val (x 0) = x := by
  rw [firstIn_apply]
  apply Finsupp.ext
  rintro (_|n)
  · simp
  · have e : x (n+1) = 0 := DFunLike.congr_fun h n
    simp [Finsupp.single_apply,e]

theorem first_kernel :
    LinearMap.ker (periodMap k).val = LinearMap.range (firstIn k).val ∧
    LinearMap.ker (periodMap k).val = (stage k 1).restrictScalars k := by
  constructor
  · ext x
    exact ⟨fun h => ⟨x 0,first_of_step_zero k x h⟩,by rintro ⟨a,rfl⟩; exact step_first k a⟩
  · ext x
    change step k x = 0 ↔ ∀ n ≥ 1, x n = 0
    constructor
    · intro h
      rintro (_|n) hn
      · omega
      · exact DFunLike.congr_fun h n
    · exact fun h => Finsupp.ext (fun n => h (n+1) (by omega))

/-- Strict dg universal property of the kernel. -/
theorem first_factor {X : DG k} (f : X ⟶ resolved k)
    (h : (f ≫ periodMap k).val = 0) : ∃! g : X ⟶ regular k, g ≫ firstIn k = f := by
  let p := (Finsupp.lapply 0 : P k →ₗ[k] k[ε]).comp f.val
  have hp (x : X.V) : (firstIn k).val (p x) = f.val x :=
    first_of_step_zero k _ (DFunLike.congr_fun h x)
  let g : X ⟶ regular k := ⟨p, by
    refine ⟨?_,?_,?_⟩
    · intro i x hx
      have e := f.property.1 i x hx
      have e0 : f.val x 0 ∈ part k (i + 2*(0 : ℕ)) := e 0
      simpa using e0
    · intro x
      apply firstIn_injective k
      rw [hp,(firstIn k).property.2.1,hp,f.property.2.1]
    · intro x
      apply firstIn_injective k
      rw [hp,(firstIn k).property.2.2,hp,f.property.2.2]⟩
  refine ⟨g,Subtype.ext (LinearMap.ext hp),?_⟩
  intro l hl
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact firstIn_injective k ((DFunLike.congr_fun (congrArg Subtype.val hl) x).trans (hp x).symm)

def insertZero : Module.End k (P k) where
  toFun x := Finsupp.onFinset (x.support.image Nat.succ)
    (fun n => match n with
      | 0 => 0
      | m+1 => x m) (by
        rintro (_|m) h
        · exact (h rfl).elim
        · exact Finset.mem_image.mpr ⟨m,Finsupp.mem_support_iff.mpr h,rfl⟩)
  map_add' x y := by apply Finsupp.ext; rintro (_|n) <;> simp
  map_smul' a x := by apply Finsupp.ext; rintro (_|n) <;> simp

theorem insert_degree (j : ℤ) (y : P k) (hy : y ∈ piece k (j+2*1)) :
    insertZero k y ∈ piece k j := by
  rintro (_|n)
  · exact Submodule.zero_mem _
  · rw [show j+2*((n+1 : ℕ) : ℤ) = j+2*1+2*n by omega]
    exact hy n

theorem insert_eps (x : P k) :
    insertZero k ((ε : k[ε]) • x) = (ε : k[ε]) • insertZero k x := by
  apply Finsupp.ext
  rintro (_|n)
  · change (0 : k[ε]) = ε * 0
    rw [mul_zero]
  · rfl

theorem step_insert (x : P k) : step k (insertZero k x) = x := Finsupp.ext fun _ => rfl

theorem insert_step (x : P k) :
    insertZero k (step k x) = x - (firstIn k).val (x 0) := by
  apply Finsupp.ext
  rintro (_|n)
  · change 0 = (x - (firstIn k).val (x 0)) 0
    rw [firstIn_apply]; simp
  · change x (n+1) = (x - (firstIn k).val (x 0)) (n+1)
    rw [firstIn_apply]; simp [Finsupp.single_apply]

theorem period_surjective : Function.Surjective (periodMap k).val :=
  fun x => ⟨insertZero k x,step_insert k x⟩

theorem insert_defect (x : P k) :
    d k (insertZero k x) - insertZero k (d k x) = (firstIn k).val (ε * x 0) := by
  change (ε : k[ε]) • step k (insertZero k x) - insertZero k ((ε : k[ε]) • step k x) = _
  rw [step_insert,insert_eps,insert_step,smul_sub,sub_sub_cancel]
  exact ((firstIn k).property.2.1 (x 0)).symm

end
end GLCSpectral
