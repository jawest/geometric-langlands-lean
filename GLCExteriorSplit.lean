import GLCKoszulExterior

/-! Split one generator off the actual exterior algebra by projection and
left contraction. This does not assume an exterior basis or a field. -/
open ExteriorAlgebra GLCKoszulExterior
namespace GLCExteriorSplit
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {R : Type u} [CommRing R]
variable {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem D_zero (x : E R V) : D (0 : Module.Dual R V) x = 0 := by
  change CliffordAlgebra.contractLeft (Q:=0) 0 x = 0
  rw [map_zero, LinearMap.zero_apply]

theorem D_map (f : V →ₗ[R] W) (l : Module.Dual R W) (x : E R V) :
    D l (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (D (l.comp f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, D_scalar, D_scalar, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul v x hx =>
    rw [map_mul, map_apply_ι, D_insert, D_insert, map_sub, map_smul, map_mul,
      map_apply_ι, hx]
    rfl

theorem map_grade (f : V →ₗ[R] W) {i : ℕ} {x : E R V}
    (hx : x ∈ ⋀[R]^i V) : ExteriorAlgebra.map f x ∈ ⋀[R]^i W := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, exteriorPower, pow_zero]
    exact ⟨r, by rw [LinearMap.toSpanSingleton_apply, Algebra.algebraMap_eq_smul_one]⟩
  | add x y p hx hy ix iy =>
    rw [map_add]
    exact Submodule.add_mem _ ix iy
  | mem_mul m hm p x hx ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [map_mul, map_apply_ι]
    exact wedge_grade (f v) ih

variable (p : Module.Dual R V) (v : V)

abbrev K := LinearMap.ker p

def q : V →ₗ[R] V := LinearMap.id - (LinearMap.toSpanSingleton R V v).comp p

theorem q_apply (w : V) : q p v w = w - p w • v := rfl

theorem p_q (hv : p v = 1) (w : V) : p (q p v w) = 0 := by
  rw [q_apply, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]

theorem q_v (hv : p v = 1) : q p v v = 0 := by rw [q_apply,hv,one_smul,sub_self]

def retract (hv : p v = 1) : V →ₗ[R] K p :=
  (q p v).codRestrict _ (p_q p v hv)

abbrev incl : K p →ₗ[R] V := (LinearMap.ker p).subtype

theorem retract_include (hv : p v = 1) : (retract p v hv).comp (incl p) = LinearMap.id := by
  ext w

  change q p v w = w
  rw [q_apply, show p w = 0 from w.property, zero_smul, sub_zero]

theorem include_retract (hv : p v = 1) : (incl p).comp (retract p v hv) = q p v := rfl

theorem split_anticomm (w : V) : ι R v * ι R w = -(ι R w * ι R v) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R:=R) v w)

/-- Projection away from a split generator is 1 minus wedge-contraction. -/
theorem project_formula (x : E R V) :
    ExteriorAlgebra.map (q p v) x = x - ι R v * D p x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, D_scalar, mul_zero, sub_zero]
  | add x y hx hy => rw [map_add,hx,hy,map_add,mul_add]; abel
  | ι_mul w x hx =>
    rw [map_mul,map_apply_ι,q_apply,map_sub,map_smul,hx,D_insert]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      ι_sq_zero, zero_mul, smul_zero, sub_zero]
    rw [split_anticomm v x, neg_mul]
    abel

theorem D_include (x : E R (K p)) : D p (ExteriorAlgebra.map (incl p) x) = 0 := by
  rw [D_map, show p.comp (incl p) = 0 by ext w; exact w.property,
    D_zero, map_zero]

theorem D_project (hv : p v = 1) (x : E R V) :
    D p (ExteriorAlgebra.map (q p v) x) = 0 := by
  rw [D_map, show p.comp (q p v) = 0 by ext w; exact p_q p v hv w, D_zero, map_zero]

theorem retract_wedge (hv : p v = 1) (x : E R V) :
    ExteriorAlgebra.map (retract p v hv) (ι R v * x) = 0 := by
  rw [map_mul,map_apply_ι,show retract p v hv v = 0 by apply Subtype.ext; exact q_v p v hv,
    map_zero,zero_mul]

theorem retract_include_apply (hv : p v = 1) (x : E R (K p)) :
    ExteriorAlgebra.map (retract p v hv) (ExteriorAlgebra.map (incl p) x) = x := by
  change ((ExteriorAlgebra.map (retract p v hv)).comp (ExteriorAlgebra.map (incl p))) x = x
  rw [map_comp_map,retract_include,map_id]; rfl

theorem include_retract_apply (hv : p v = 1) (x : E R V) :
    ExteriorAlgebra.map (incl p) (ExteriorAlgebra.map (retract p v hv) x) =
      ExteriorAlgebra.map (q p v) x := by
  change ((ExteriorAlgebra.map (incl p)).comp (ExteriorAlgebra.map (retract p v hv))) x = _
  rw [map_comp_map,include_retract]

def read (hv : p v = 1) : E R V →ₗ[R] (E R (K p) × E R (K p)) :=
  (ExteriorAlgebra.map (retract p v hv)).toLinearMap.prod
    ((ExteriorAlgebra.map (retract p v hv)).toLinearMap.comp (D p))

def assemble : E R (K p) × E R (K p) →ₗ[R] E R V :=
  (ExteriorAlgebra.map (incl p)).toLinearMap.coprod
    ((LinearMap.mulLeft R (ι R v)).comp (ExteriorAlgebra.map (incl p)).toLinearMap)

theorem read_apply (hv : p v = 1) (x : E R V) :
    read p v hv x = (ExteriorAlgebra.map (retract p v hv) x,
      ExteriorAlgebra.map (retract p v hv) (D p x)) := rfl

theorem assemble_apply (a b : E R (K p)) :
    assemble p v (a,b) = ExteriorAlgebra.map (incl p) a +
      ι R v * ExteriorAlgebra.map (incl p) b := rfl

theorem assemble_read (hv : p v = 1) (x : E R V) : assemble p v (read p v hv x) = x := by
  rw [read_apply,assemble_apply,include_retract_apply,include_retract_apply,
    project_formula,project_formula,D_square,mul_zero,sub_zero,sub_add_cancel]

theorem read_assemble (hv : p v = 1) (a b : E R (K p)) :
    read p v hv (assemble p v (a,b)) = (a,b) := by
  rw [assemble_apply,read_apply,map_add,retract_include_apply,retract_wedge,add_zero,
    map_add,D_include,zero_add,D_insert,hv,one_smul,D_include,mul_zero,sub_zero,
    retract_include_apply]

/-- Actual exterior algebra split, with the order (skip, take). -/
def splitEquiv (hv : p v = 1) : E R V ≃ₗ[R] (E R (K p) × E R (K p)) :=
  LinearEquiv.ofLinear (read p v hv) (assemble p v)
    (LinearMap.ext (fun x => by rcases x with ⟨a,b⟩; exact read_assemble p v hv a b))
    (LinearMap.ext (assemble_read p v hv))

theorem read_first_grade (hv : p v = 1) {i : ℕ} {x : E R V}
    (hx : x ∈ ⋀[R]^i V) :
    (read p v hv x).1 ∈ ⋀[R]^i (K p) :=
  map_grade (retract p v hv) hx

theorem read_second_grade (hv : p v = 1) {i : ℕ} {x : E R V}
    (hx : x ∈ ⋀[R]^(i+1) V) :
    (read p v hv x).2 ∈ ⋀[R]^i (K p) :=
  map_grade (retract p v hv) (D_grade p hx).1

theorem read_second_zero (hv : p v = 1) {x : E R V} (hx : x ∈ ⋀[R]^0 V) :
    (read p v hv x).2 = 0 := by
  rw [read_apply, (D_grade p hx).2 rfl, map_zero]

theorem assemble_grade {i : ℕ} {a b : E R (K p)}
    (ha : a ∈ ⋀[R]^(i+1) (K p)) (hb : b ∈ ⋀[R]^i (K p)) :
    assemble p v (a,b) ∈ ⋀[R]^(i+1) V := by
  rw [assemble_apply]
  exact Submodule.add_mem _ (map_grade (incl p) ha) (wedge_grade v (map_grade (incl p) hb))

abbrev grade (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V] (i : ℕ) :=
  ↥(⋀[R]^i V)

def gradeRead (hv : p v = 1) (i : ℕ) :
    grade R V (i+1) →ₗ[R] (grade R (K p) (i+1) × grade R (K p) i) :=
  (((LinearMap.fst R _ _).comp (read p v hv)).comp (Submodule.subtype _)).codRestrict _
      (fun a => read_first_grade p v hv a.property) |>.prod
    ((((LinearMap.snd R _ _).comp (read p v hv)).comp (Submodule.subtype _)).codRestrict _
      (fun a => read_second_grade p v hv a.property))

def gradeAssemble (i : ℕ) :
    (grade R (K p) (i+1) × grade R (K p) i) →ₗ[R] grade R V (i+1) :=
  ((assemble p v).comp
    ((Submodule.subtype (⋀[R]^(i+1) (K p))).prodMap
      (Submodule.subtype (⋀[R]^i (K p))))).codRestrict _
      (fun a => assemble_grade p v a.1.property a.2.property)

theorem gradeRead_assemble (hv : p v = 1) (i : ℕ)
    (a : grade R (K p) (i+1)) (b : grade R (K p) i) :
    gradeRead p v hv i (gradeAssemble p v i (a,b)) = (a,b) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst (read_assemble p v hv a b)
  · exact congrArg Prod.snd (read_assemble p v hv a b)

theorem gradeAssemble_read (hv : p v = 1) (i : ℕ) (a : grade R V (i+1)) :
    gradeAssemble p v i (gradeRead p v hv i a) = a :=
  Subtype.ext (assemble_read p v hv a)

/-- The actual homogeneous-degree product decomposition, matching the
positive cone terms, for any split generator over any commutative ring. -/
def gradeEquiv (hv : p v = 1) (i : ℕ) :
    grade R V (i+1) ≃ₗ[R] (grade R (K p) (i+1) × grade R (K p) i) :=
  LinearEquiv.ofLinear (gradeRead p v hv i) (gradeAssemble p v i)
    (LinearMap.ext (fun x => by rcases x with ⟨a,b⟩; exact gradeRead_assemble p v hv i a b))
    (LinearMap.ext (gradeAssemble_read p v hv i))

def zeroRead (hv : p v = 1) : grade R V 0 →ₗ[R] grade R (K p) 0 :=
  (((ExteriorAlgebra.map (retract p v hv)).toLinearMap).comp (Submodule.subtype _)).codRestrict _
    (fun a => map_grade (retract p v hv) a.property)

def zeroAssemble : grade R (K p) 0 →ₗ[R] grade R V 0 :=
  ((ExteriorAlgebra.map (incl p)).toLinearMap.comp (Submodule.subtype _)).codRestrict _
    (fun a => map_grade (incl p) a.property)

def zeroEquiv (hv : p v = 1) : grade R V 0 ≃ₗ[R] grade R (K p) 0 :=
  LinearEquiv.ofLinear (zeroRead p v hv) (zeroAssemble p)
    (LinearMap.ext (fun a => Subtype.ext (retract_include_apply p v hv a)))
    (LinearMap.ext (fun a => Subtype.ext (by
      change ExteriorAlgebra.map (incl p) (ExteriorAlgebra.map (retract p v hv) a) = (a:E R V)
      rw [include_retract_apply, project_formula,(D_grade p a.property).2 rfl,mul_zero,sub_zero])))

/-- Contraction by any second functional has the signed cone matrix with
respect to the split exterior decomposition. -/
theorem D_assemble (l : Module.Dual R V) (a b : E R (K p)) :
    D l (assemble p v (a,b)) =
      assemble p v (D (l.comp (incl p)) a + l v • b, -D (l.comp (incl p)) b) := by
  rw [assemble_apply,map_add,D_map,D_insert,D_map,assemble_apply,map_add,map_smul,map_neg,mul_neg]
  abel

theorem read_D_assemble (hv : p v = 1) (l : Module.Dual R V) (a b : E R (K p)) :
    read p v hv (D l (assemble p v (a,b))) =
      (D (l.comp (incl p)) a + l v • b, -D (l.comp (incl p)) b) := by
  rw [D_assemble,read_assemble]

section Change
variable (e : V ≃ₗ[R] W)

def gradeMap (f : V →ₗ[R] W) (i : ℕ) : grade R V i →ₗ[R] grade R W i :=
  ((ExteriorAlgebra.map f).toLinearMap.comp (Submodule.subtype _)).codRestrict _
    (fun a => map_grade f a.property)

theorem map_equiv_symm (x : E R V) :
    ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap x) = x := by
  change ((ExteriorAlgebra.map e.symm.toLinearMap).comp (ExteriorAlgebra.map e.toLinearMap)) x = x
  rw [map_comp_map, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id by ext y; simp,
    map_id]; rfl

def gradeMapEquiv (i : ℕ) : grade R V i ≃ₗ[R] grade R W i :=
  LinearEquiv.ofLinear (gradeMap e.toLinearMap i) (gradeMap e.symm.toLinearMap i)
    (LinearMap.ext (fun x => Subtype.ext (map_equiv_symm e.symm x)))
    (LinearMap.ext (fun x => Subtype.ext (map_equiv_symm e x)))

end Change

section Coordinates
variable (R) (n : ℕ)

def lastAxis : Fin (n+1) → R := Pi.single (Fin.last n) 1

def lastDual : Module.Dual R (Fin (n+1) → R) := LinearMap.proj (Fin.last n)

theorem lastDual_axis : lastDual R n (lastAxis R n) = 1 := by
  simp [lastDual,lastAxis]

/-- The complement of the final axis is the actual kernel of evaluation,
not a choice of an abstract free module of the correct rank. -/
def kerLastEquiv : K (lastDual R n) ≃ₗ[R] (Fin n → R) where
  toFun x i := x.val i.castSucc
  invFun x := ⟨Fin.snoc x 0, by simp [lastDual]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change Fin.snoc (α := fun _ => R) (fun j => x.val j.castSucc) 0 i = x.val i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact x.property.symm
    · exact Fin.snoc_castSucc _ _ _
  right_inv x := by
    funext i
    change Fin.snoc (α := fun _ => R) x 0 i.castSucc = x i
    exact Fin.snoc_castSucc _ _ _
  map_add' x y := rfl
  map_smul' r x := rfl

/-- The recursive exterior-power Pascal isomorphism in the actual
coordinate module, with (old degree, old degree minus one) order. -/
def coordinateGradeEquiv (i : ℕ) :
    grade R (Fin (n+1) → R) (i+1) ≃ₗ[R]
      (grade R (Fin n → R) (i+1) × grade R (Fin n → R) i) :=
  gradeEquiv (lastDual R n) (lastAxis R n) (lastDual_axis R n) i ≪≫ₗ
    (gradeMapEquiv (kerLastEquiv R n) (i+1)).prodCongr (gradeMapEquiv (kerLastEquiv R n) i)

def coordinateZeroEquiv :
    grade R (Fin (n+1) → R) 0 ≃ₗ[R] grade R (Fin n → R) 0 :=
  zeroEquiv (lastDual R n) (lastAxis R n) (lastDual_axis R n) ≪≫ₗ
    gradeMapEquiv (kerLastEquiv R n) 0

theorem lastDual_old (j : Fin n) : lastDual R n (Pi.single j.castSucc 1) = 0 := by
  simp [lastDual,Pi.single_apply,Fin.castSucc_ne_last]

theorem coordinate_pair_read (j : Fin n) :
    (read (lastDual R n) (lastAxis R n) (lastDual_axis R n)
      (ι R (lastAxis R n) * ι R (Pi.single j.castSucc 1))).1 = 0 ∧
    (read (lastDual R n) (lastAxis R n) (lastDual_axis R n)
      (ι R (lastAxis R n) * ι R (Pi.single j.castSucc 1))).2 =
      ι R (retract (lastDual R n) (lastAxis R n) (lastDual_axis R n) (Pi.single j.castSucc 1)) := by
  rw [read_apply,retract_wedge,D_insert,lastDual_axis,one_smul]
  change 0 = 0 ∧ ExteriorAlgebra.map _ (ι R (Pi.single j.castSucc 1) -
    ι R (lastAxis R n) * CliffordAlgebra.contractLeft (Q:=0) (lastDual R n)
      (ι R (Pi.single j.castSucc 1))) = _
  rw [CliffordAlgebra.contractLeft_ι,lastDual_old,map_zero,mul_zero,sub_zero,map_apply_ι]
  exact ⟨rfl,rfl⟩

theorem coordinate_pair_reverse (j : Fin n) :
    (read (lastDual R n) (lastAxis R n) (lastDual_axis R n)
      (ι R (Pi.single j.castSucc 1) * ι R (lastAxis R n))).2 =
      -ι R (retract (lastDual R n) (lastAxis R n) (lastDual_axis R n) (Pi.single j.castSucc 1)) := by
  rw [split_anticomm (Pi.single j.castSucc 1) (lastAxis R n),map_neg]
  exact congrArg Neg.neg (coordinate_pair_read R n j).2

end Coordinates
end
end GLCExteriorSplit
