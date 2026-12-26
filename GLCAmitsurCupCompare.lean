import GLCAmitsurCupLaw

/-! Comparison before good truncation. On embedded matrices the
intrinsic product is ordinary graded composition. On all inputs the
double-projection formula differs by an explicit bilinear homotopy. -/
open CategoryTheory Simplicial
namespace GLCAmitsurCup
open GLCAmitsurWord
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}



def liftV (B : Type u) [CommRing B] [Algebra A B] (x : Entries X Y) : Maps B X Y :=
  extendRows (atVertices B x)

theorem liftV_nil (B : Type u) [CommRing B] [Algebra A B] (x : Entries X Y) (i) :
    pre (unitAt B X i) (liftV B x i i (nil i)) = post (unitAt B Y i) x :=
  congrArg (fun t : Rows B X Y => t i i (nil i)) (read_extend (atVertices B x))

theorem liftV_cons (B : Type u) [CommRing B] [Algebra A B] (x : Entries X Y)
    (a : i ⟶ j) (w : Word j k) : liftV B x i k (cons a w) = 0 := by
  funext m n
  simp only [liftV,extendRows,atVertices,Pi.zero_apply,prolong_zero]

theorem strict (B : Type u) [CommRing B] [Algebra A B] {p q : ℤ}
    {y : Entries Y Z} {x : Entries X Y} (hy : Supported p y) (hx : Supported q x) :
    cup (oddD p) q (liftV B y) (liftV B x) = liftV B (dot q x y) := by
  funext i j w
  cases w with
  | nil i =>
    have h := (cup_ok (B := B) (vertex_ok hy) (vertex_ok hx)).1 i i (nil i)
    apply along_ext (𝟙 i) h (legal (atVertices B (dot q x y)) i i (nil i))
    intro m n
    have e : pre (unitAt B X i) (dot q (liftV B x i i (nil i)) (liftV B y i i (nil i))) =
        pre (unitAt B X i) (liftV B (dot q x y) i i (nil i)) := by
      rw [pre_dot,liftV_nil,← dot_pre,liftV_nil,dot_post,liftV_nil]
    exact congrFun (congrFun e m) n
  | cons a w =>
    have h : prefixRow a (liftV B x i) = 0 := by funext j w; exact liftV_cons B x a w
    simp [cup,cuts,liftV_cons,h,cuts_zero,sg]

variable (ε : B →ₗ[A] A)

def transferred (q : ℤ) (y : Maps B Y Z) (x : Maps B X Y) : Maps B X Z :=
  liftV B (dot q (baseL ε (readRows x)) (baseL ε (readRows y)))

theorem via_projection {p q : ℤ} (y : productPart B Y Z p) (x : productPart B X Y q) :
    transferred ε q y.val x.val = liftV B (dot q
      (((projection X Y ε).f q).hom x).val (((projection Y Z ε).f p).hom y).val) := rfl

theorem res_ok {p : ℤ} {y : Maps B Y Z} (hy : Admissible p y) :
    Admissible p (residual ε y) := by
  rw [residual_eq]
  exact vertex_ok (show Supported p _ from (out ε p (⟨y,hy⟩ : productPart B Y Z p)).property)

theorem res_product {p q : ℤ} {y : Maps B Y Z} {x : Maps B X Y}
    (hy : Admissible p y) (hx : Admissible q x) :
    cup (oddD p) q (residual ε y) (residual ε x) = transferred ε q y x := by
  rw [residual_eq,residual_eq]
  exact strict B (p := p) (q := q)
    (out ε p (⟨y,hy⟩ : productPart B Y Z p)).property
    (out ε q (⟨x,hx⟩ : productPart B X Y q)).property

theorem res_d (p : Bool) (y : Maps B Y Z) :
    mapD p (residual ε y) = residual ε (mapD p y) := by
  rw [residual_eq,residual_eq,mapD,mapD,read_extend,vertex_total,read_extend,base_total]

def correction (p q : ℤ) (y : Maps B Y Z) (x : Maps B X Y) :=
  cup (oddD (p-1)) q (mapK ε y) x + sg (oddD p) (cup (oddD p) (q-1) (residual ε y) (mapK ε x))

theorem correction_ok {p q : ℤ} {y : Maps B Y Z} {x : Maps B X Y}
    (hy : Admissible p y) (hx : Admissible q x) :
    Admissible (p+q-1) (correction ε p q y x) := by
  have a := cup_ok (mapK_ok ε hy) hx
  have b := cup_ok (res_ok ε hy) (mapK_ok ε hx)
  rw [show p-1+q = p+q-1 by omega] at a
  rw [show p+(q-1) = p+q-1 by omega] at b
  apply (productPart B X Z (p+q-1)).add_mem a
  unfold sg
  split
  · exact (productPart B X Z (p+q-1)).neg_mem b
  · exact b

theorem cup_add_left (p : Bool) (q : ℤ) (y z : Maps B Y Z) (x : Maps B X Y) :
    cup p q (y+z) x = cup p q y x + cup p q z x := funext fun _ => add_cuts _ _ _ _ _
theorem cup_add_right (p : Bool) (q : ℤ) (y : Maps B Y Z) (x v : Maps B X Y) :
    cup p q y (x+v) = cup p q y x + cup p q y v := funext fun _ => cuts_add _ _ _ _ _
theorem D_add (p : Bool) (y z : Maps B Y Z) :
    mapD p (y+z) = mapD p y + mapD p z :=
  map_add (extendL.comp ((totalL p).comp readL)) y z
theorem D_neg (p : Bool) (y : Maps B Y Z) :
    mapD p (-y) = -mapD p y :=
  map_neg (extendL.comp ((totalL p).comp readL)) y
theorem prev_odd (p : ℤ) : oddD (p-1) = !oddD p := by
  have t := next_odd (p-1)
  rw [sub_add_cancel] at t
  rw [t,Bool.not_not]

theorem compare (hε : ε 1 = 1) {p q : ℤ} {y : Maps B Y Z} {x : Maps B X Y}
    (hy : Admissible p y) (hx : Admissible q x) :
    mapD (oddD (p+q-1)) (correction ε p q y x) +
      correction ε (p+1) q (mapD (oddD p) y) x +
      sg (oddD p) (correction ε p (q+1) y (mapD (oddD q) x)) =
      cup (oddD p) q y x - transferred ε q y x := by
  have a := leibniz (mapK_ok ε hy) hx
  have b := leibniz (res_ok ε hy) (mapK_ok ε hx)
  rw [show p-1+q = p+q-1 by omega,sub_add_cancel,prev_odd] at a
  rw [show p+(q-1) = p+q-1 by omega,sub_add_cancel,res_d] at b
  have c := congrArg (fun t => cup (oddD p) q t x)
    (eq_sub_iff_add_eq.mp (GLCAmitsurWord.homotopy ε hε (oddD p) hy.1))
  have d := congrArg (cup (oddD p) q (residual ε y))
    (eq_sub_iff_add_eq.mp (GLCAmitsurWord.homotopy ε hε (oddD q) hx.1))
  dsimp only at c d
  rw [cup_add_left,cup_add_left] at c
  rw [cup_add_right,cup_add_right, res_product ε hy hx] at d
  simp only [correction,add_sub_cancel_right,prev_odd,next_odd,D_add]
  simp only [prev_odd,next_odd] at a b
  rw [a,← c,← d]
  cases hp : oddD p <;> rw [hp] at b <;>
    simp only [sg,if_true,Bool.false_eq_true,if_false,Bool.not_false,Bool.not_true,
      D_neg,b] <;> abel

end
end GLCAmitsurCup
