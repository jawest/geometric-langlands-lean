import GLCKoszulIteration
import GLCTorusKoszul

/-! The signed cone-to-exterior comparison. The exterior algebra is over the
ambient ring, not the residue field. The differential contracts with the
linear functional whose values on the chosen vectors are the regular scalars.
The newest cone generator is wedged on the left. -/
open CategoryTheory CategoryTheory.Limits
open scoped Pointwise
namespace GLCKoszulExterior
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open GLCRegularQuotientResolution GLCKoszulIteration RingTheory.Sequence ExteriorAlgebra

variable {R : Type u} [CommRing R] {V : Type u} [AddCommGroup V] [Module R V]

abbrev E (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V] := ExteriorAlgebra R V

def D (l : Module.Dual R V) : (E R V) →ₗ[R] (E R V) :=
  CliffordAlgebra.contractLeft (Q := 0) l

theorem D_insert (l : Module.Dual R V) (v : V) (x : (E R V)) :
    D l (ι R v * x) = l v • x - ι R v * D l x :=
  CliffordAlgebra.contractLeft_ι_mul l v x

theorem D_square (l : Module.Dual R V) (x : (E R V)) : D l (D l x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft l x

theorem D_scalar (l : Module.Dual R V) (r : R) :
    D l (algebraMap R (E R V) r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap 0 l r

theorem wedge_grade (v : V) {i : ℕ} {x : (E R V)} (hx : x ∈ ⋀[R]^i V) :
    ι R v * x ∈ ⋀[R]^(i+1) V := by
  rw [exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hx

theorem D_grade (l : Module.Dual R V) {i : ℕ} {x : (E R V)} (hx : x ∈ ⋀[R]^i V) :
    D l x ∈ ⋀[R]^i.pred V ∧ (i = 0 → D l x = 0) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    exact ⟨(D_scalar l r).symm ▸ Submodule.zero_mem _, fun _ => D_scalar l r⟩
  | add x y p hx hy ix iy =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ ix.1 iy.1, fun hp => by rw [ix.2 hp, iy.2 hp, add_zero]⟩
  | mem_mul m hm p x hx ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [D_insert, Nat.pred_succ]
    refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) ?_, by simp⟩
    cases p with
    | zero => rw [ih.2 rfl, mul_zero]; exact Submodule.zero_mem _
    | succ p => exact wedge_grade v ih.1

/-- Extend any graded comparison by one actual signed cone. -/
def extendMap {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (_r : R) (v : V) (f : ∀ i, X P i →ₗ[R] (E R V)) :
    ∀ i, terms P (R:=R) i →ₗ[R] (E R V)
  | 0 => f 0
  | i+1 => (f (i+1)).coprod ((LinearMap.mulLeft R (ι R v)).comp (f i))

theorem extend_zero {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (r : R) (v : V) (f : ∀ i, X P i →ₗ[R] (E R V)) (x : X P 0) :
    extendMap P r v f 0 x = f 0 x := rfl

theorem extend_succ {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (r : R) (v : V) (f : ∀ i, X P i →ₗ[R] (E R V)) (i : ℕ)
    (x : X P (i+1)) (y : X P i) :
    extendMap P r v f (i+1) (x,y) = f (i+1) x + ι R v * f i y := rfl

theorem extend_grade {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (r : R) (v : V) (f : ∀ i, X P i →ₗ[R] (E R V))
    (hf : ∀ i x, f i x ∈ ⋀[R]^i V) :
    ∀ i x, extendMap P r v f i x ∈ ⋀[R]^i V := by
  rintro (_|i) x
  · exact hf 0 x
  · obtain ⟨a,b⟩ := x
    rw [extend_succ]
    exact Submodule.add_mem _ (hf _ a) (wedge_grade v (hf _ b))

theorem extend_chain {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (r : R) (v : V) (l : Module.Dual R V) (hv : l v = r)
    (f : ∀ i, X P i →ₗ[R] (E R V))
    (hzero : ∀ x, D l (f 0 x) = 0)
    (hf : ∀ i x, D l (f (i+1) x) = f i (d P i x)) :
    ∀ i x, D l (extendMap P r v f (i+1) x) =
      extendMap P r v f i (arrow P r i x) := by
  rintro (_|i) ⟨a,b⟩
  · change D l (f 1 a + ι R v * f 0 b) = f 0 (firstArrow P r (a,b))
    rw [map_add, hf, D_insert, hv, hzero, mul_zero, sub_zero, firstArrow_apply, map_add, map_smul]
  · change D l (f (i+2) a + ι R v * f (i+1) b) =
      extendMap P r v f (i+1) (upperArrow P r i (a,b))
    rw [map_add, hf, D_insert, hv, hf, upperArrow_apply, extend_succ,
      map_add, map_smul, map_neg, mul_neg]
    abel

set_option linter.unusedVariables false in
/-- Iterate the comparison over a list of vectors, taking a cone at their
functional values. The output is a family of actual resolution-term maps. -/
def iterateMap (vs : List V) (l : Module.Dual R V) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
      (h : IsWeaklyRegular M (vs.map l)) (f : ∀ i, X P i →ₗ[R] (E R V)),
      ∀ i, X (iterate (vs.map l) P h) i →ₗ[R] (E R V)
  | M, P, h, f, i => by
    cases vs with
    | nil => exact f i
    | cons v vs =>
      let hr := (isWeaklyRegular_cons_iff M (l v) (vs.map l)).1 h
      exact iterateMap vs l (resolution P (l v) hr.1) hr.2 (extendMap P (l v) v f) i

set_option linter.unusedVariables false in
theorem iterateMap_grade (vs : List V) (l : Module.Dual R V) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
      (h : IsWeaklyRegular M (vs.map l)) (f : ∀ i, X P i →ₗ[R] (E R V))
      (hf : ∀ i x, f i x ∈ ⋀[R]^i V),
      ∀ i x, iterateMap vs l P h f i x ∈ ⋀[R]^i V := by
  induction vs with
  | nil => intro M P h f hf i x; exact hf i x
  | cons v vs ih =>
    intro M P h f hf i x
    let hr := (isWeaklyRegular_cons_iff M (l v) (vs.map l)).1 h
    exact ih (resolution P (l v) hr.1) hr.2 (extendMap P (l v) v f)
      (extend_grade P (l v) v f hf) i x

set_option linter.unusedVariables false in
theorem iterateMap_chain (vs : List V) (l : Module.Dual R V) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
      (h : IsWeaklyRegular M (vs.map l)) (f : ∀ i, X P i →ₗ[R] (E R V))
      (hf : ∀ i x, f i x ∈ ⋀[R]^i V)
      (hc : ∀ i x, D l (f (i+1) x) = f i (d P i x)),
      ∀ i x, D l (iterateMap vs l P h f (i+1) x) =
        iterateMap vs l P h f i (d (iterate (vs.map l) P h) i x) := by
  induction vs with
  | nil => intro M P h f hf hc i x; exact hc i x
  | cons v vs ih =>
    intro M P h f hf hc i x
    let hr := (isWeaklyRegular_cons_iff M (l v) (vs.map l)).1 h
    apply ih (resolution P (l v) hr.1) hr.2 (extendMap P (l v) v f)
      (extend_grade P (l v) v f hf)
    intro j y
    change D l (extendMap P (l v) v f (j+1) y) =
      extendMap P (l v) v f j (((complex P (l v)).d (j+1) j).hom y)
    rw [differential]
    exact extend_chain P (l v) v l rfl f (fun a => (D_grade l (hf 0 a)).2 rfl) hc j y

/-- The ordinary ring resolution starts with scalar inclusion. -/
def seed : ∀ i, X (ringResolution (R:=R)) i →ₗ[R] E R V
  | 0 => Algebra.linearMap R (E R V)
  | _+1 => 0

theorem seed_grade (i : ℕ) (x : X (ringResolution (R:=R)) i) :
    seed (V:=V) i x ∈ ⋀[R]^i V := by
  cases i with
  | zero =>
    change algebraMap R (E R V) x ∈ (LinearMap.range (ι R : V →ₗ[R] E R V)) ^ 0
    rw [pow_zero]
    exact ⟨x, by rw [LinearMap.toSpanSingleton_apply, Algebra.algebraMap_eq_smul_one]⟩
  | succ i => exact Submodule.zero_mem _

theorem seed_chain (l : Module.Dual R V) (i : ℕ)
    (x : X (ringResolution (R:=R)) (i+1)) :
    D l (seed (V:=V) (i+1) x) = seed (V:=V) i (d ringResolution i x) := by
  have hx : x = 0 := congrArg (fun f : X (ringResolution (R:=R)) (i+1) ⟶
      X (ringResolution (R:=R)) (i+1) => f x)
      ((ringResolution_length (R:=R) (i+1) (by omega)).eq_of_src (𝟙 _) 0)
  rw [hx, map_zero, map_zero, map_zero, map_zero]

def comparison (vs : List V) (l : Module.Dual R V)
    (h : IsWeaklyRegular R (vs.map l)) :
    ∀ i, X (iterate (vs.map l) ringResolution h) i →ₗ[R] E R V :=
  iterateMap vs l ringResolution h seed

theorem comparison_grade (vs : List V) (l : Module.Dual R V)
    (h : IsWeaklyRegular R (vs.map l)) (i : ℕ) (x : X (iterate (vs.map l) ringResolution h) i) :
    comparison vs l h i x ∈ ⋀[R]^i V :=
  iterateMap_grade vs l ringResolution h seed seed_grade i x

theorem comparison_chain (vs : List V) (l : Module.Dual R V)
    (h : IsWeaklyRegular R (vs.map l)) (i : ℕ) (x : X (iterate (vs.map l) ringResolution h) (i+1)) :
    D l (comparison vs l h (i+1) x) =
      comparison vs l h i (d (iterate (vs.map l) ringResolution h) i x) :=
  iterateMap_chain vs l ringResolution h seed seed_grade (seed_chain l) i x

/-- At homogeneous left degree i, contraction is a graded derivation. -/
theorem D_leibniz (l : Module.Dual R V) {i : ℕ} {x : E R V}
    (hx : x ∈ ⋀[R]^i V) (y : E R V) :
    D l (x*y) = D l x * y + (-1 : R)^i • (x * D l y) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [D_scalar, zero_mul, zero_add, pow_zero, one_smul]
    exact CliffordAlgebra.contractLeft_algebraMap_mul l r y
  | add x z i hx hz ix iz =>
    rw [add_mul, map_add, ix, iz, map_add, add_mul, add_mul, smul_add]
    abel
  | mem_mul m hm i x hx ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [mul_assoc, D_insert, ih, D_insert, sub_mul, smul_mul_assoc, mul_add,
      mul_smul_comm, ← mul_assoc, pow_succ, mul_neg, mul_one, neg_smul]
    simp only [mul_assoc]
    abel

/-- The explicit top vector in the two-generator iterated cone is the
reverse wedge, since the last generator enters on the left. -/
def topTwo (l : Module.Dual R V) (u v : V)
    (h : IsWeaklyRegular R ([u,v].map l)) :
    X (iterate ([u,v].map l) ringResolution h) 2 :=
  (0,(0,(1:R)))

theorem topTwo_read (l : Module.Dual R V) (u v : V)
    (h : IsWeaklyRegular R ([u,v].map l)) :
    comparison [u,v] l h 2 (topTwo l u v h) = ι R v * ι R u := by
  simp only [comparison, iterateMap, topTwo, extendMap, LinearMap.coprod_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Prod.fst_zero, map_zero, zero_add, seed,
    Algebra.linearMap_apply, map_one, mul_one]
  change (0 + ι R u * 0) + ι R v * (0 + ι R u * algebraMap R (E R V) 1) = _
  simp

def topThree (l : Module.Dual R V) (u v w : V)
    (h : IsWeaklyRegular R ([u,v,w].map l)) :
    X (iterate ([u,v,w].map l) ringResolution h) 3 :=
  (0,(0,(0,(1:R))))

theorem topThree_read (l : Module.Dual R V) (u v w : V)
    (h : IsWeaklyRegular R ([u,v,w].map l)) :
    comparison [u,v,w] l h 3 (topThree l u v w h) =
      ι R w * (ι R v * ι R u) := by
  simp only [comparison, iterateMap, topThree, extendMap, LinearMap.coprod_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Prod.fst_zero, map_zero, zero_add, seed,
    Algebra.linearMap_apply, map_one, mul_one]
  change ((0 + ι R u * 0) + ι R v * (0 + ι R u * 0)) +
    ι R w * ((0 + ι R u * 0) + ι R v * (0 + ι R u * algebraMap R (E R V) 1)) = _
  simp

theorem D_pair (l : Module.Dual R V) (u v : V) :
    D l (ι R u * ι R v) = l u • ι R v - l v • ι R u := by
  rw [D_insert]
  change l u • ι R v - ι R u * CliffordAlgebra.contractLeft (Q:=0) l (ι R v) = _
  rw [CliffordAlgebra.contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def]

/-- In coordinates (u,v), the old syzygy (-v,u) is the differential of
the *forward* wedge, hence the negative of the iterated cone top. -/
theorem topTwo_old_orientation (l : Module.Dual R V) (u v : V)
    (h : IsWeaklyRegular R ([u,v].map l)) :
    D l (comparison [u,v] l h 2 (-topTwo l u v h)) =
      (-l v) • ι R u + l u • ι R v := by
  rw [map_neg, map_neg, topTwo_read, D_pair, neg_smul]
  abel

/-- All three signs in a reverse-ordered three-generator cone. -/
theorem topThree_boundary (l : Module.Dual R V) (u v w : V)
    (h : IsWeaklyRegular R ([u,v,w].map l)) :
    comparison [u,v,w] l h 2 (d (iterate ([u,v,w].map l) ringResolution h) 2
        (topThree l u v w h)) =
      l w • (ι R v * ι R u) - l v • (ι R w * ι R u) +
        l u • (ι R w * ι R v) := by
  rw [← comparison_chain, topThree_read, D_insert, D_pair, mul_sub,
    mul_smul_comm, mul_smul_comm]
  abel

/-- A selection of positions from the chronological list, tracking the
initial and resulting homological degrees. Repeated vectors at distinct
positions are not identified. -/
inductive Pick : List V → ℕ → ℕ → Type u
  | nil (i : ℕ) : Pick [] i i
  | skip {v : V} {vs : List V} {i j : ℕ} (p : Pick vs i j) : Pick (v::vs) i j
  | take {v : V} {vs : List V} {i j : ℕ} (p : Pick vs (i+1) j) : Pick (v::vs) i j

def skipTerm {M : ModuleCat.{u} R} (P : ProjectiveResolution M) :
    ∀ i, X P i → terms P i
  | 0, x => x
  | _+1, x => (x,0)

theorem extend_skip {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (r : R) (v : V) (f : ∀ i, X P i →ₗ[R] E R V) (i : ℕ) (x : X P i) :
    extendMap P r v f i (skipTerm P i x) = f i x := by
  cases i with
  | zero => rfl
  | succ i =>
    change extendMap P r v f (i+1) (x,0) = _
    rw [extend_succ, map_zero, mul_zero, add_zero]

theorem extend_take {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (r : R) (v : V) (f : ∀ i, X P i →ₗ[R] E R V) (i : ℕ) (x : X P i) :
    extendMap P r v f (i+1) (0,x) = ι R v * f i x := by
  rw [extend_succ, map_zero, zero_add]

def pickWord : ∀ {vs : List V} {i j : ℕ}, Pick vs i j → E R V → E R V
  | _, _, _, .nil _, x => x
  | _, _, _, .skip p, x => pickWord p x
  | _, _, _, @Pick.take _ v _ _ _ p, x => pickWord p (ι R v * x)

set_option linter.unusedVariables false in
def pickTerm {vs : List V} {i j : ℕ} (p : Pick vs i j) (l : Module.Dual R V) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
      (h : IsWeaklyRegular M (vs.map l)), X P i → X (iterate (vs.map l) P h) j := by
  induction p with
  | nil i => intro M P h x; exact x
  | @skip v vs i j p ih =>
    intro M P h x
    let hr := (isWeaklyRegular_cons_iff M (l v) (vs.map l)).1 h
    exact ih (resolution P (l v) hr.1) hr.2 (skipTerm P i x)
  | @take v vs i j p ih =>
    intro M P h x
    let hr := (isWeaklyRegular_cons_iff M (l v) (vs.map l)).1 h
    exact ih (resolution P (l v) hr.1) hr.2 (0,x)

set_option linter.unusedVariables false in
theorem iterateMap_pick {vs : List V} {i j : ℕ} (p : Pick vs i j)
    (l : Module.Dual R V) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
      (h : IsWeaklyRegular M (vs.map l)) (f : ∀ n, X P n →ₗ[R] E R V)
      (x : X P i), iterateMap vs l P h f j (pickTerm p l P h x) = pickWord p (f i x) := by
  induction p with
  | nil i => intro M P h f x; rfl
  | @skip v vs i j p ih =>
    intro M P h f x
    let hr := (isWeaklyRegular_cons_iff M (l v) (vs.map l)).1 h
    change iterateMap vs l (resolution P (l v) hr.1) hr.2 (extendMap P (l v) v f) j
      (pickTerm p l (resolution P (l v) hr.1) hr.2 (skipTerm P i x)) = pickWord p (f i x)
    rw [ih]
    exact congrArg (pickWord p) (extend_skip P (l v) v f i x)
  | @take v vs i j p ih =>
    intro M P h f x
    let hr := (isWeaklyRegular_cons_iff M (l v) (vs.map l)).1 h
    change iterateMap vs l (resolution P (l v) hr.1) hr.2 (extendMap P (l v) v f) j
      (pickTerm p l (resolution P (l v) hr.1) hr.2 (0,x)) =
      pickWord p (ι R v * f i x)
    rw [ih]
    exact congrArg (pickWord p) (extend_take P (l v) v f i x)

/-- Every recursively selected coordinate vector in the actual free
resolution maps to its reverse-ordered wedge monomial, in every degree. -/
theorem comparison_pick {vs : List V} {j : ℕ} (p : Pick vs 0 j)
    (l : Module.Dual R V) (h : IsWeaklyRegular R (vs.map l)) :
    comparison vs l h j (pickTerm p l ringResolution h (1 : R)) = pickWord p 1 := by
  rw [comparison, iterateMap_pick]
  change pickWord p (algebraMap R (E R V) 1) = _
  rw [map_one]

section Torus
open GLCTorusFrame GLCTorusRegularCoordinates
variable (k : Type u) [Field k] (n : ℕ)

abbrev A := GLCTorusFrame.R k n
abbrev Vectors := Fin n → A k n

def axisVector (j : Fin n) : Vectors k n := Pi.single j 1

def scalarFunctional : Module.Dual (A k n) (Vectors k n) :=
  ∑ j : Fin n, coord k n j • LinearMap.proj j

theorem scalarFunctional_axis (j : Fin n) :
    scalarFunctional k n (axisVector k n j) = coord k n j := by
  classical
  simp [scalarFunctional, axisVector, LinearMap.sum_apply, Pi.single_apply,
    Finset.sum_ite_eq', eq_comm]

def vectors : List (Vectors k n) := (List.finRange n).map (axisVector k n)

theorem vectors_values : (vectors k n).map (scalarFunctional k n) = GLCKoszulIteration.coords k n := by
  rw [vectors, List.map_map, GLCKoszulIteration.coords]
  apply List.map_congr_left
  intro j hj
  exact scalarFunctional_axis k n j

theorem vectors_regular : IsWeaklyRegular (A k n) ((vectors k n).map (scalarFunctional k n)) := by
  rw [vectors_values]
  exact (coords_regular k n).toIsWeaklyRegular

/-- The coordinate comparison applies to the actual all-rank regular list
in the Laurent algebra, with its ambient (unreduced) coefficients. -/
def torusComparison (i : ℕ) :
    X (iterate ((vectors k n).map (scalarFunctional k n)) ringResolution (vectors_regular k n)) i
      →ₗ[A k n] E (A k n) (Vectors k n) :=
  comparison (vectors k n) (scalarFunctional k n) (vectors_regular k n) i

theorem torusComparison_chain (i : ℕ)
    (x : X (iterate ((vectors k n).map (scalarFunctional k n)) ringResolution (vectors_regular k n)) (i+1)) :
    D (scalarFunctional k n) (torusComparison k n (i+1) x) =
      torusComparison k n i (d (iterate ((vectors k n).map (scalarFunctional k n))
        ringResolution (vectors_regular k n)) i x) :=
  comparison_chain (vectors k n) (scalarFunctional k n) (vectors_regular k n) i x

end Torus
end
end GLCKoszulExterior
