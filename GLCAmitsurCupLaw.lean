import GLCAmitsurCupFace

/-! The horizontal and vertical Leibniz identities for the intrinsic
word convolution, with the sign determined by the later degree. -/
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



variable (p : Bool) (q : ℤ) (y : Maps B Y Z)

def headDot (q : ℤ) (x : Entries X Y) (v : Row B Y Z i) : Row B X Z i :=
  fun j w => dot q x (v j w)

theorem rest_dot (x : Entries X Y) (v : Row B Y Z i) :
    rest (headDot q x v) = headDot q x (rest v) := by
  funext j w
  induction w with
  | nil => simp [rest,headDot]
  | @cons i j k a w ih =>
    have t : prefixRow a (headDot q x v) = headDot q x (prefixRow a v) := rfl
    have s : merge a (headDot q x v) k w = dot q x (merge a v k w) := by
      cases w with
      | nil => exact (dot_post _ _ _ _).symm
      | cons => rfl
    rw [rest,t,ih,s]
    simp only [headDot,rest,dot_sub]

theorem rest_sum (x v : Row B X Y i) : rest (x+v) = rest x + rest v := by
  have h := rest_sub (x+v) v
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

theorem prefix_cuts (x : Row B X Y i) (a : i ⟶ j) :
    prefixRow a (cuts p y q x) = headDot q (x _ (nil _)) (prefixRow a (y i)) +
      sg p (cuts p y (q-1) (prefixRow a x)) := by
  funext k w; cases p <;> simp [prefixRow,cuts,sg,headDot]

theorem merge_cuts (x : Row B X Y i) (a : i ⟶ j) (w : Word j k) :
    merge a (cuts p y q x) k w =
      dot q (x _ (nil _)) (merge a (y i) k w) +
      (cuts p y q (merge a x) k w -
        dot q (x _ (nil _)) (pre ((diagramOf B Y).map a) (y j k w))) := by
  cases w with
  | nil => cases p <;> simp [merge,cuts,dot_pre,dot_post,sg]
  | cons b w =>
    have t : prefixRow b (merge a x) = prefixRow (a ≫ b) x := rfl
    cases p <;> simp [merge,cuts,dot_pre,t,sg]

theorem rest_sign (x : Row B X Y i) : rest (sg p x) = sg p (rest x) := by
  cases p
  · rfl
  · simpa [sg,rest_zero] using rest_sub (0 : Row B X Y i) x

theorem rest_cuts (x : Row B X Y i) (w : Word i j) :
    rest (cuts p y q x) j w =
      sg p (cuts p y (q+1) (rest x) j w) - cuts (!p) (hd y) q x j w := by
  induction w generalizing q with
  | nil => cases p <;> simp [hd,start,rest,cuts,sg]
  | @cons i j k a w ih =>
    have t : prefixRow a (rest x) = merge a x - rest (prefixRow a x) := by
      funext k v; rw [prefixRow,rest]; rfl
    rw [rest,merge_cuts,prefix_cuts,rest_sum,rest_dot,rest_sign]
    have z := ih (q-1) (prefixRow a x)
    rw [sub_add_cancel] at z
    cases p <;> simp only [cuts,hd,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,start,rest,
      t,add_sub_cancel_right,headDot,zero_dot,dot_sub,cuts_sub,sg,Bool.not_true,Bool.not_false,
      if_true, Bool.false_eq_true, if_false,z] <;> abel

theorem cuts_pull (x : Row B X Y i) (a : U ⟶ X) :
    cuts p y q (pull a x) = pull a (cuts p y q x) := by
  funext j w
  induction w generalizing q with
  | nil => simp [pull,cuts,pre_dot]
  | @cons i j k b w ih =>
    have t : prefixRow b (pull a x) = pull a (prefixRow b x) := rfl
    cases p <;> simp only [pull,cuts,t,ih,pre_dot,map_add,sg,if_true,
      Bool.false_eq_true,if_false,map_neg]

theorem hd_cup (x : Maps B X Y) :
    hd (cup p q y x) = cup (!p) q (hd y) x + sg p (cup p (q+1) y (hd x)) := by
  funext i j w
  have t : start (cup p q y x) i j w =
      sg p (cuts p y (q+1) (start x i) j w) := by
    cases w with
    | nil => cases p <;> simp [start,cuts,sg]
    | @cons i j k a w =>
      have g : prefixRow a (start x i) = pull ((diagramOf B X).map a) (x j) := rfl
      rw [cuts,g,add_sub_cancel_right,cuts_pull]
      cases p <;> simp [start,pull,cup,sg]
  change start (cup p q y x) i j w - rest (cuts p y q (x i)) j w = _
  rw [t,rest_cuts]
  cases p <;> simp only [cup,hd,cuts_sub,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,sg,
    if_true,Bool.false_eq_true,if_false] <;> abel

theorem axis_dot (r : Bool) (n : ℕ) {x : Entries X Y} (hx : Supported q x)
    (v : Entries Y Z) :
    axis (xor p r) n (dot q x v) =
      dot q x (axis p n v) + sg p (dot (q+1) (vertical r x) v) := by
  unfold axis
  split
  · exact dot_vertical q p r hx _
  · rw [show (!xor p r) = xor (!p) r by cases p <;> cases r <;> rfl,
      LinearMap.neg_apply,dot_vertical q _ _ hx]
    cases p <;> simp [sg,dot_neg] <;> abel

theorem vd_cuts (r : Bool) {x : Row B X Y i} (hx : Fits q x) (w : Word i j) :
    signed (xor p r) (cuts p y q x) j w =
      cuts (!p) (vd p y) q x j w + sg p (cuts p y (q+1) (signed r x) j w) := by
  induction w generalizing q r with
  | nil i => simpa [cuts,signed,len,axis,vd] using
      dot_vertical q p r (show Supported q (x i (nil i)) by simpa [len] using hx i (nil i)) (y i i (nil i))
  | @cons i j k a w ih =>
    have t : prefixRow a (signed r x) = -signed (!r) (prefixRow a x) := by
      funext k v; simp [prefixRow,signed,len,axis_step]
    have s : Supported q (x i (nil i)) := by simpa [len] using hx i (nil i)
    have d : axis (xor p r) (len (cons a w))
        (sg p (cuts p y (q-1) (prefixRow a x) k w)) =
        -sg p (signed (xor p (!r)) (cuts p y (q-1) (prefixRow a x)) k w) := by
      rw [len,axis_step,show (!xor p r) = xor p (!r) by cases p <;> cases r <;> rfl]
      cases p <;> simp [signed,sg]
    rw [signed,cuts,map_add,axis_dot _ _ _ _ s,d,ih _ (!r) (prefix_fits hx a),
      sub_add_cancel,cuts,cuts,t,cuts_neg,add_sub_cancel_right]
    have b : signed r x i (nil i) = vertical r (x i (nil i)) := by simp [signed,axis,len]
    rw [b]
    cases p <;> simp only [vd,signed,sg,if_true,Bool.false_eq_true,if_false,Pi.neg_apply,
      Bool.not_true,Bool.not_false] <;> abel

theorem cuts_add (x v : Row B X Y i) :
    cuts p y q (x+v) = cuts p y q x + cuts p y q v := by
  have h := cuts_sub p q y (x+v) v
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

theorem add_cuts (z : Maps B Y Z) (x : Row B X Y i) :
    cuts p (y+z) q x = cuts p y q x + cuts p z q x := by
  funext j w
  induction w generalizing q with
  | nil => simp [cuts,dot_add]
  | cons a w ih => cases p <;> simp [cuts,dot_add,ih,sg] <;> abel

theorem smul_cuts (c : A) (x : Row B X Y i) :
    cuts p (c • y) q x = c • cuts p y q x := by
  have h (q : ℤ) {Y Z : Complex A} (a : Entries X Y) (b : Entries Y Z) :
      dot q a (c • b) = c • dot q a b := by
    funext m n; simp [dot,Linear.comp_smul]
  funext j w
  induction w generalizing q with
  | nil => simp [cuts,h]
  | cons a w ih => cases p <;> simp [cuts,h,ih,sg,smul_add]

theorem cuts_smul (c : A) (x : Row B X Y i) :
    cuts p y q (c • x) = c • cuts p y q x := by
  have h (q : ℤ) {Y Z : Complex A} (a : Entries X Y) (b : Entries Y Z) :
      dot q (c • a) b = c • dot q a b := by
    funext m n; simp [dot,Linear.smul_comp]
  funext j w
  induction w generalizing q with
  | nil => simp [cuts,h]
  | cons a w ih =>
    have e : prefixRow a (c • x) = c • prefixRow a x := rfl
    cases p <;> simp [cuts,h,e,ih,sg,smul_add]

theorem parity (d e : ℤ) : oddD (d+e) = xor (oddD d) (oddD e) := by
  unfold oddD
  by_cases h : d%2=1 <;> by_cases t : e%2=1 <;>
    simp [h,t] <;> omega

theorem leibniz {p q : ℤ} {x : Maps B X Y} {y : Maps B Y Z}
    (hy : Admissible p y) (hx : Admissible q x) :
    mapD (oddD (p+q)) (cup (oddD p) q y x) =
      cup (oddD (p+1)) q (mapD (oddD p) y) x +
      sg (oddD p) (cup (oddD p) (q+1) y (mapD (oddD q) x)) := by
  have v : vd (xor (oddD p) (oddD q)) (cup (oddD p) q y x) =
      cup (!oddD p) q (vd (oddD p) y) x +
      sg (oddD p) (cup (oddD p) (q+1) y (vd (oddD q) x)) := by
    funext i j w
    have e := vd_cuts (oddD p) q y (oddD q) (x := x i) (hx.2.2 i) w
    simp only [cup,vd,Pi.add_apply]
    rw [e]
    cases oddD p <;> rfl
  rw [raw_D _ (cup_ok hy hx).1,raw_D _ hx.1,raw_D _ hy.1,parity,next_odd,hd_cup,v]
  funext i
  cases oddD p <;> simp only [cup,Pi.add_apply,sg,Pi.neg_apply,add_cuts,cuts_add,
    if_true,Bool.false_eq_true,if_false] <;> abel

def convolution (B : Type u) [CommRing B] [Algebra A B] (X Y Z : Complex A) (p q : ℤ) :
    productPart B Y Z p →ₗ[A] productPart B X Y q →ₗ[A] productPart B X Z (p+q) where
  toFun y :=
    { toFun := fun x => ⟨cup (oddD p) q y.val x.val,cup_ok y.property x.property⟩
      map_add' := fun x v => Subtype.ext (funext fun i => cuts_add _ q y.val (x.val i) (v.val i))
      map_smul' := fun c x => Subtype.ext (funext fun i => cuts_smul _ q y.val c (x.val i)) }
  map_add' := fun y z => LinearMap.ext fun x => Subtype.ext
    (funext fun i => add_cuts _ q y.val z.val (x.val i))
  map_smul' := fun c y => LinearMap.ext fun x => Subtype.ext
    (funext fun i => smul_cuts _ q y.val c (x.val i))

theorem convolution_d {p q : ℤ} (g : productPart B Y Z p) (f : productPart B X Y q) :
    (productStep B X Z (p+q) (convolution B X Y Z p q g f)).val =
      (convolution B X Y Z (p+1) q (productStep B Y Z p g) f).val +
      sg (oddD p) (convolution B X Y Z p (q+1) g (productStep B X Y q f)).val :=
  leibniz (x := f.val) (y := g.val) g.property f.property

end
end GLCAmitsurCup
