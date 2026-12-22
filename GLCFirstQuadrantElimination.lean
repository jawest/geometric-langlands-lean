import GLCFirstQuadrantCoordinates

/-! Leading-column elimination for the first-quadrant cohomology edge.
Uncompiled draft: first justify the column conditions of a total cocycle. -/
open CategoryTheory CategoryTheory.Limits
open GLCAmitsurAugmentation GLCFirstQuadrantCoordinates
open scoped BigOperators
namespace GLCFirstQuadrantElimination
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

/-- Vanishing before the indicated horizontal column. -/
def BelowZero (n p : ℕ) (z : (T).X n) : Prop :=
  ∀ i j (e : i+j=n), i<p → project K i j n e z = 0

theorem element_ext (n : ℕ) (x y : (T).X n)
    (h : ∀ i j (e : i+j=n), project K i j n e x = project K i j n e y) :
    x = y := by
  calc
    x = ((∑ i : Fin (n+1), coordinate K n i ≫ summandIn K n i) :
        (T).X n ⟶ (T).X n) x := by rw [sum_coordinates, ModuleCat.id_apply]
    _ = ((∑ i : Fin (n+1), coordinate K n i ≫ summandIn K n i) :
        (T).X n ⟶ (T).X n) y := by
      change (∑ i : Fin (n+1), coordinate K n i ≫ summandIn K n i).hom x =
        (∑ i : Fin (n+1), coordinate K n i ≫ summandIn K n i).hom y
      simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      change summandIn K n i (coordinate K n i x) = summandIn K n i (coordinate K n i y)
      unfold coordinate
      rw [h]
    _ = y := by rw [sum_coordinates, ModuleCat.id_apply]

theorem leading_vertical (p q n : ℕ) (e : p+q=n)
    (z : (T).X n) (hz : (T).d n (n+1) z = 0) (hs : BelowZero K n p z) :
    (K.X p).d q (q+1) (project K p q n e z) = 0 := by
  cases p with
  | zero =>
    have h : q=n := by omega
    subst q
    change (K.X 0).d n (n+1) ((edge K).f n z) = 0
    rw [apply_comp_eq_comp ((edge K).comm n (n+1)), hz, map_zero]
  | succ p =>
    have h := apply_comp_eq (differential_to_interior K p q n (by omega)) z
    rw [hz, map_zero] at h
    change 0 = (K.d p (p+1)).f (q+1) (project K p (q+1) n (by omega) z) +
      ((-1 : ℤˣ)^(p+1)) • ((K.X (p+1)).d q (q+1) (project K (p+1) q n e z)) at h
    rw [hs p (q+1) (by omega) (Nat.lt_succ_self p), map_zero, zero_add] at h
    exact (smul_eq_zero_iff_eq ((-1 : ℤˣ)^(p+1))).mp h.symm

/-- The next total-coordinate equation makes the leading vertical class
a horizontal cycle. This statement includes the bottom row. -/
theorem leading_horizontal_closed (p q n : ℕ) (e : p+q=n)
    (z : (T).X n) (hz : (T).d n (n+1) z = 0) (hs : BelowZero K n p z) :
    HomologicalComplex.homologyMap (K.d p (p+1)) q
      (cycleClass (K.X p) q (project K p q n e z) (leading_vertical K p q n e z hz hs)) = 0 := by
  obtain ⟨hcy, hm⟩ := cycleClass_map (K.X p) (K.X (p+1)) (K.d p (p+1)) q _
    (leading_vertical K p q n e z hz hs)
  rw [hm]
  apply (cycleClass_zero_iff (K.X (p+1)) q _ hcy).mpr
  cases q with
  | zero =>
    have h : p=n := by omega
    subst p
    rw [prev_zero]
    refine ⟨0, ?_⟩
    have hd := apply_comp_eq (differential_to_bottom K n) z
    rw [hz, map_zero, ModuleCat.comp_apply] at hd
    rw [map_zero]
    exact hd
  | succ q =>
    rw [prev_succ]
    let b := project K (p+1) q n (by omega) z
    refine ⟨((-1 : ℤˣ)^p) • b, ?_⟩
    have hd := apply_comp_eq (differential_to_interior K p q n (by omega)) z
    rw [hz, map_zero] at hd
    change 0 = (K.d p (p+1)).f (q+1) (project K p (q+1) n e z) +
      ((-1 : ℤˣ)^(p+1)) • ((K.X (p+1)).d q (q+1) b) at hd
    rw [pow_succ', mul_smul, Units.neg_smul, one_smul] at hd
    have he : (K.d p (p+1)).f (q+1) (project K p (q+1) n e z) =
        ((-1 : ℤˣ)^p) • ((K.X (p+1)).d q (q+1) b) := by
      apply sub_eq_zero.mp
      simpa only [sub_eq_add_neg] using hd.symm
    rw [he]
    simp only [Units.smul_def, map_zsmul]

end
end GLCFirstQuadrantElimination

namespace GLCFirstQuadrantElimination
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

theorem cycleClass_sub (D : CochainComplex (ModuleCat.{u} A) ℕ) (q : ℕ) (x y : D.X q)
    (hx : D.d q (q+1) x = 0) (hy : D.d q (q+1) y = 0) :
    cycleClass D q (x-y) (by rw [map_sub,hx,hy,sub_zero]) =
      cycleClass D q x hx - cycleClass D q y hy := by
  have hd : D.d q (q+1) (x-y) = 0 := by rw [map_sub,hx,hy,sub_zero]
  have he := cycleClass_add D q (x-y) y hd hy
  have hh : cycleClass D q (x-y+y) (by rw [map_add,hd,hy,add_zero]) =
      cycleClass D q x hx := by
    congr 1
    exact sub_add_cancel x y
  rw [hh] at he
  exact eq_sub_iff_add_eq.mpr he.symm

/-- Choose the two pieces of a leading primitive: a closed horizontal
preimage and a vertical primitive of the remaining difference. -/
theorem choose_pieces (p q n : ℕ) (e : p+1+q=n) (z : (T).X n)
    (hz : (T).d n (n+1) z = 0) (hs : BelowZero K n (p+1) z)
    (hex : (verticalHomologyRow K q).ExactAt (p+1)) :
    ∃ w : (K.X p).X q, (K.X p).d q (q+1) w = 0 ∧
      ∃ a : (K.X (p+1)).X ((up).prev q),
        (K.X (p+1)).d ((up).prev q) q a =
          project K (p+1) q n e z - (K.d p (p+1)).f q w := by
  rw [HomologicalComplex.exactAt_iff' _ p (p+1) (p+1+1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex
  change Function.Exact ((verticalHomologyRow K q).d p (p+1))
    ((verticalHomologyRow K q).d (p+1) (p+1+1)) at hex
  rw [verticalHomologyRow_d, verticalHomologyRow_d] at hex
  let x := project K (p+1) q n e z
  have hx := leading_vertical K (p+1) q n e z hz hs
  obtain ⟨w,hw⟩ := (hex (cycleClass (K.X (p+1)) q x hx)).mp
    (leading_horizontal_closed K (p+1) q n e z hz hs)
  obtain ⟨w,hwy,rfl⟩ := cycleClass_lift (K.X p) q w
  refine ⟨w,hwy,?_⟩
  obtain ⟨hy,hy'⟩ := cycleClass_map (K.X p) (K.X (p+1)) (K.d p (p+1)) q w hwy
  have hxy : (K.X (p+1)).d q (q+1) (x - (K.d p (p+1)).f q w) = 0 := by
    rw [map_sub,hx,hy,sub_zero]
  apply (cycleClass_zero_iff (K.X (p+1)) q _ hxy).mp
  rw [cycleClass_sub _ _ _ _ hx hy, ← hy']
  exact sub_eq_zero.mpr hw.symm

end
end GLCFirstQuadrantElimination

namespace GLCFirstQuadrantElimination
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

theorem project_insertion (p q n : ℕ) (e : p+q=n) (x : (K.X p).X q) :
    project K p q n e (K.ιTotal up p q n e x) = x :=
  apply_comp_id (ι_project K p q n e) x

theorem project_other_insertion (p q i j n : ℕ) (e : p+q=n) (eh : i+j=n)
    (h : p≠i) (x : (K.X p).X q) :
    project K i j n eh (K.ιTotal up p q n e x) = 0 :=
  apply_comp_zero (ι_project_other K p q i j n e eh h) x

theorem d_insertion (p q n : ℕ) (e : p+q=n) (x : (K.X p).X q) :
    (T).d n (n+1) (K.ιTotal up p q n e x) =
      K.ιTotal up (p+1) q (n+1) (by change p+1+q=n+1; omega) ((K.d p (p+1)).f q x) +
      ((-1 : ℤˣ)^p) •
        K.ιTotal up p (q+1) (n+1) (by change p+(q+1)=n+1; omega) ((K.X p).d q (q+1) x) :=
  apply_comp_eq (differential_from K p q n e) x

theorem unit_powers_square (p : ℕ) : ((-1 : ℤˣ)^p) * (-1)^p = 1 := by
  rw [← mul_pow]
  simp

theorem map_units_smul {X Y : ModuleCat.{u} A} (f : X ⟶ Y) (r : ℤˣ) (x : X) :
    f (r • x) = r • f x := by
  simp only [Units.smul_def, map_zsmul]

theorem below_sub (n p : ℕ) (z w : (T).X n)
    (hz : BelowZero K n p z) (hw : BelowZero K n p w) :
    BelowZero K n p (z-w) := by
  intro i j e hi
  rw [map_sub, hz i j e hi, hw i j e hi, sub_zero]

theorem cancel_leading (p q n : ℕ) (e : p+1+q=n+1) (z : (T).X (n+1))
    (hz : (T).d (n+1) (n+1+1) z = 0) (hs : BelowZero K (n+1) (p+1) z)
    (hex : (verticalHomologyRow K q).ExactAt (p+1)) :
    ∃ b : (T).X n, BelowZero K n p b ∧
      BelowZero K (n+1) (p+2) (z - (T).d n (n+1) b) := by
  have hp := choose_pieces K p q (n+1) e z hz hs hex
  cases q with
  | zero =>
    have en : n=p := by omega
    subst n
    rw [prev_zero] at hp
    obtain ⟨w, hw, a, ha⟩ := hp
    have heq : (K.d p (p+1)).f 0 w = project K (p+1) 0 (p+1) e z := by
      have hzero := (K.X (p+1)).shape 0 0 (by decide)
      rw [hzero] at ha
      change 0 = _ at ha
      exact (sub_eq_zero.mp ha.symm).symm
    refine ⟨K.ιTotal up p 0 p rfl w, ?_, ?_⟩
    · intro i j eh hi
      exact project_other_insertion K p 0 i j p rfl eh (by omega) w
    · intro i j eh hi
      rw [map_sub, d_insertion, hw, map_zero, smul_zero, add_zero, heq]
      by_cases h : i=p+1
      · subst i
        have hj : j=0 := by omega
        subst j
        rw [project_insertion, sub_self]
      · rw [project_other_insertion K _ _ _ _ _ _ _ (by omega), hs i j eh (by omega),
          sub_zero]
  | succ q =>
    rw [prev_succ] at hp
    obtain ⟨w, hw, a, ha⟩ := hp
    let b : (T).X n := K.ιTotal up p (q+1) n (by change p+(q+1)=n; omega) w +
      K.ιTotal up (p+1) q n (by change p+1+q=n; omega) (((-1 : ℤˣ)^(p+1)) • a)
    refine ⟨b, ?_, ?_⟩
    · intro i j eh hi
      unfold b
      rw [map_add, project_other_insertion K _ _ _ _ _ _ _ (by omega),
        project_other_insertion K _ _ _ _ _ _ _ (by omega), add_zero]
    · have hd :
          (T).d n (n+1) b =
            K.ιTotal up (p+1) (q+1) (n+1) e (project K (p+1) (q+1) (n+1) e z) +
              K.ιTotal up (p+2) q (n+1) (by change p+2+q=n+1; omega)
                ((K.d (p+1) (p+2)).f q (((-1 : ℤˣ)^(p+1)) • a)) := by
        unfold b
        rw [map_add, d_insertion, d_insertion, hw, map_zero, smul_zero, add_zero]
        have hv :
            ((-1 : ℤˣ)^(p+1)) • K.ιTotal up (p+1) (q+1) (n+1) e
              ((K.X (p+1)).d q (q+1) (((-1 : ℤˣ)^(p+1)) • a)) =
            K.ιTotal up (p+1) (q+1) (n+1) e ((K.X (p+1)).d q (q+1) a) := by
          rw [map_units_smul, map_units_smul, smul_smul, unit_powers_square, one_smul]
        rw [hv, ha, map_sub]
        abel
      intro i j eh hi
      rw [map_sub, hd, map_add, project_other_insertion K (p+2) q i j (n+1) _ eh (by omega),
        add_zero]
      by_cases h : i=p+1
      · subst i
        have hj : j=q+1 := by omega
        subst j
        rw [project_insertion, sub_self]
      · rw [project_other_insertion K _ _ _ _ _ _ _ (by omega), hs i j eh (by omega),
          sub_zero]

end
end GLCFirstQuadrantElimination

namespace GLCFirstQuadrantElimination
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

/-- Each vertical-cohomology row is exact in strictly positive columns. -/
def PositiveExact : Prop :=
  ∀ p q : ℕ, (verticalHomologyRow K q).ExactAt (p+1)

theorem below_mono {n p q : ℕ} {z : (T).X n} (h : BelowZero K n q z) (hpq : p≤q) :
    BelowZero K n p z := by
  intro i j e hi
  exact h i j e (by omega)

theorem below_zero (n p : ℕ) : BelowZero K n p 0 := by
  intro i j e _
  exact map_zero (project K i j n e).hom

theorem below_add {n p : ℕ} {x y : (T).X n}
    (hx : BelowZero K n p x) (hy : BelowZero K n p y) : BelowZero K n p (x+y) := by
  intro i j e h
  rw [map_add, hx i j e h, hy i j e h, add_zero]

theorem below_all {n p : ℕ} {x : (T).X n} (h : BelowZero K n p x) (hn : n<p) :
    x = 0 := by
  apply element_ext K
  intro i j e
  rw [h i j e (by omega), map_zero]

/-- Iterate leading-column cancellation through the entire finite diagonal,
retaining the support bound on the chosen primitive. -/
theorem exhaust (hp : PositiveExact K) (n k : ℕ) (z : (T).X (n+1))
    (hz : (T).d (n+1) (n+1+1) z = 0) (hs : BelowZero K (n+1) (k+1) z) :
    ∃ b : (T).X n, BelowZero K n k b ∧ (T).d n (n+1) b = z := by
  generalize hm : n+1-k = m
  induction m generalizing k z with
  | zero =>
    refine ⟨0, below_zero K n k, ?_⟩
    rw [map_zero, below_all K hs (by omega)]
  | succ m ih =>
    let q := n-k
    have e : k+1+q=n+1 := by dsimp [q]; omega
    obtain ⟨b, hb, hc⟩ := cancel_leading K k q n e z hz hs (hp k q)
    have hz' : (T).d (n+1) (n+1+1) (z - (T).d n (n+1) b) = 0 := by
      rw [map_sub, hz, apply_comp_zero ((T).d_comp_d n (n+1) (n+1+1)), sub_zero]
    obtain ⟨b', hb', hh⟩ := ih (k+1) _ hz' hc (by omega)
    refine ⟨b+b', below_add K hb (below_mono K hb' (by omega)), ?_⟩
    rw [map_add, hh]
    abel

end
end GLCFirstQuadrantElimination

namespace GLCFirstQuadrantElimination
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up
local notation "E" => edge K

/-- Once the edge of a total cocycle is a vertical boundary, eliminate
column zero using its primitive and then eliminate all positive columns. -/
theorem edge_injective (hp : PositiveExact K) (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (E) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro h hh
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift (T) n h
  obtain ⟨hy, hm⟩ := cycleClass_map (T) (K.X 0) (E) n x hx
  have hb := (cycleClass_zero_iff (K.X 0) n _ hy).mp (hm.symm.trans hh)
  apply (cycleClass_zero_iff (T) n x hx).mpr
  cases n with
  | zero =>
    rw [prev_zero] at hb ⊢
    obtain ⟨w, hw⟩ := hb
    rw [(K.X 0).shape 0 0 (by decide)] at hw
    change 0 = project K 0 0 0 rfl x at hw
    refine ⟨0, ?_⟩
    have hzero : BelowZero K 0 1 x := by
      intro i j e hi
      obtain rfl : i=0 := by omega
      obtain rfl : j=0 := by omega
      exact hw.symm
    rw [map_zero, below_all K hzero (by decide)]
  | succ n =>
    rw [prev_succ] at hb ⊢
    obtain ⟨w, hw⟩ := hb
    let b := K.ιTotal up 0 n n (Nat.zero_add n) w
    have hd : (E).f (n+1) ((T).d n (n+1) b) = (E).f (n+1) x := by
      rw [← apply_comp_eq_comp ((E).comm n (n+1))]
      change (K.X 0).d n (n+1) (project K 0 n n (Nat.zero_add n) b) = _
      rw [show project K 0 n n (Nat.zero_add n) b = w from project_insertion K 0 n n _ w]
      exact hw
    have hs : BelowZero K (n+1) 1 (x-(T).d n (n+1) b) := by
      intro i j e hi
      obtain rfl : i=0 := by omega
      obtain rfl : j=n+1 := by omega
      rw [map_sub]
      exact sub_eq_zero.mpr hd.symm
    have hz : (T).d (n+1) (n+1+1) (x-(T).d n (n+1) b) = 0 := by
      rw [map_sub, hx, apply_comp_zero ((T).d_comp_d n (n+1) (n+1+1)), sub_zero]
    obtain ⟨c, _hc, hd'⟩ := exhaust K hp n 0 _ hz hs
    refine ⟨b+c, ?_⟩
    rw [map_add, hd']
    abel

/-- Correct the first obstruction using column one only, leaving the
given representative in column zero unchanged. -/
theorem lift_edge_first (n : ℕ) (x : (K.X 0).X n)
    (hx : (K.X 0).d n (n+1) x = 0)
    (hh : HomologicalComplex.homologyMap (K.d 0 1) n (cycleClass (K.X 0) n x hx) = 0) :
    ∃ y : (T).X n, (E).f n y = x ∧
      BelowZero K (n+1) 2 ((T).d n (n+1) y) := by
  obtain ⟨hy, hm⟩ := cycleClass_map (K.X 0) (K.X 1) (K.d 0 1) n x hx
  have hb := (cycleClass_zero_iff (K.X 1) n _ hy).mp (hm.symm.trans hh)
  cases n with
  | zero =>
    rw [prev_zero] at hb
    obtain ⟨w, hw⟩ := hb
    rw [(K.X 1).shape 0 0 (by decide)] at hw
    change 0 = _ at hw
    refine ⟨K.ιTotal up 0 0 0 rfl x, project_insertion K _ _ _ _ _, ?_⟩
    rw [d_insertion, hx, ← hw, map_zero, map_zero, smul_zero, add_zero]
    exact below_zero K 1 2
  | succ n =>
    rw [prev_succ] at hb
    obtain ⟨w, hw⟩ := hb
    let a := K.ιTotal up 0 (n+1) (n+1) (Nat.zero_add (n+1)) x
    let b := K.ιTotal up 1 n (n+1) (by change 1+n=n+1; omega) w
    refine ⟨a+b, ?_, ?_⟩
    · change project K 0 (n+1) (n+1) (Nat.zero_add (n+1)) (a+b) = x
      unfold a b
      rw [map_add, project_insertion, project_other_insertion K _ _ _ _ _ _ _ (by decide),
        add_zero]
    · intro i j e hi
      have hd : (T).d (n+1) (n+1+1) (a+b) =
          K.ιTotal up 2 n (n+1+1) (by change 2+n=n+1+1; omega) ((K.d 1 2).f n w) := by
        unfold a b
        rw [map_add, d_insertion, d_insertion, hx, map_zero, smul_zero, add_zero, hw]
        simp only [pow_one, Units.neg_smul, one_smul]
        abel
      rw [hd, project_other_insertion K _ _ _ _ _ _ _ (by omega)]

/-- Positive-column exactness supplies total cycles representing every
class in the horizontal kernel. -/
theorem lift_edge_cycle (hp : PositiveExact K) (n : ℕ) (x : (K.X 0).X n)
    (hx : (K.X 0).d n (n+1) x = 0)
    (hh : HomologicalComplex.homologyMap (K.d 0 1) n (cycleClass (K.X 0) n x hx) = 0) :
    ∃ y : (T).X n, (T).d n (n+1) y = 0 ∧ (E).f n y = x := by
  obtain ⟨y,hy,hs⟩ := lift_edge_first K n x hx hh
  obtain ⟨b,hb,hdb⟩ := exhaust K hp n 1 ((T).d n (n+1) y)
    (apply_comp_zero ((T).d_comp_d n (n+1) (n+1+1)) y) hs
  refine ⟨y-b, by rw [map_sub, hdb, sub_self], ?_⟩
  have h0 : (E).f n b = 0 := hb 0 n (Nat.zero_add n) (by decide)
  rw [map_sub, hy, h0, sub_zero]

/-- The finite-diagonal edge map onto the actual cohomology kernel,
under exactness in the positive horizontal columns. -/
theorem edgeToKernel_isIso (hp : PositiveExact K) (n : ℕ) :
    IsIso (edgeToKernel K n) := by
  have hi : Function.Injective (edgeToKernel K n) := by
    intro x y h
    apply edge_injective K hp n
    rw [← apply_comp_eq (edgeToKernel_read K n), h]
    exact apply_comp_eq (edgeToKernel_read K n) y
  have hs : Function.Surjective (edgeToKernel K n) := by
    intro h
    let z := kernel.ι (HomologicalComplex.homologyMap (K.d 0 1) n) h
    have hc : HomologicalComplex.homologyMap (K.d 0 1) n z = 0 :=
      apply_comp_zero (kernel.condition _) h
    obtain ⟨x,hx,hx'⟩ := cycleClass_lift (K.X 0) n z
    rw [← hx'] at hc
    obtain ⟨y,hy,hey⟩ := lift_edge_cycle K hp n x hx hc
    refine ⟨cycleClass (T) n y hy, ?_⟩
    apply (ModuleCat.mono_iff_injective (kernel.ι _)).mp inferInstance
    rw [apply_comp_eq (edgeToKernel_read K n)]
    obtain ⟨hye,hle⟩ := cycleClass_map (T) (K.X 0) (E) n y hy
    rw [hle]
    change _ = z
    rw [← hx']
    congr 1
  haveI := (ModuleCat.mono_iff_injective _).mpr hi
  haveI := (ModuleCat.epi_iff_surjective _).mpr hs
  exact isIso_of_mono_of_epi _

end
end GLCFirstQuadrantElimination
