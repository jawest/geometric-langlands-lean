import GLCAmitsurWord

/-! The prism recursion. Shift the suffix and insert a tail after each
prefix with alternating signs. Subtract this sum from the head term.
Evaluation always acts on the fresh slot only. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWord
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

variable (ε : B →ₗ[A] A)

def stretch (x : Row B X Y (T i)) : Row B X Y i :=
  fun j w => post (discard ε Y j) (x _ (raise w))

def insertAt (u : l ⟶ T i) (x : Row B X Y l) : Row B X Y i :=
  stretch ε (prefixRow u x)

def prism : ∀ {i}, Row B X Y i → Row B X Y i
  | i, x, _, nil _ => insertAt ε (tail i) x _ (nil i)
  | i, x, _, cons a w => insertAt ε (tail i) x _ (cons a w) - prism (prefixRow a x) _ w

def K (x : Rows B X Y) : Rows B X Y :=
  fun i => insertAt ε (head i) (x ⦋0⦌) - prism ε (x i)

theorem stretch_rest (x : Row B X Y (T i)) :
    stretch ε (rest x) = rest (stretch ε x) := by
  funext j w
  induction w with
  | nil => simp [stretch, raise, rest]
  | cons a w ih =>
    have e : stretch ε (merge (shift a) x) = merge a (stretch ε x) := by
      funext k v
      cases v with
      | nil =>
        funext m n
        simp only [stretch, merge, post, LinearMap.coe_mk, AddHom.coe_mk, raise, GLCAmitsurBarLinear.discard,
          Category.assoc]
        exact congrArg (fun f => x _ (nil _) m n ≫ f) (lower_natural ε Y n a).symm
      | cons => simp only [stretch, raise, merge, shift_comp]
    have z : prefixRow a (stretch ε x) = stretch ε (prefixRow (shift a) x) := rfl
    conv_rhs => rw [rest, ← e, z, ← ih]
    simp only [stretch, raise, rest, map_sub]

theorem insert_sub (u : l ⟶ T i) (x y : Row B X Y l) :
    insertAt ε u (x - y) = insertAt ε u x - insertAt ε u y := by
  funext j w
  exact map_sub (post (discard ε Y j)) _ _

theorem prism_sub (x y : Row B X Y i) :
    prism ε (x - y) = prism ε x - prism ε y := by
  funext j w
  induction w with
  | nil => simp only [prism, insert_sub, Pi.sub_apply]
  | cons a w ih =>
    have e : prefixRow a (x-y) = prefixRow a x - prefixRow a y := rfl
    simp only [prism, insert_sub, e, ih, Pi.sub_apply]
    abel

theorem insert_rest (u : l ⟶ T i) (x : Row B X Y l) (a : i ⟶ j) (w : Word j k) :
    insertAt ε u (rest x) k (cons a w) =
      insertAt ε (u ≫ shift a) x k w - rest (insertAt ε u x) k (cons a w) := by
  unfold insertAt
  rw [← stretch_rest]
  change post (discard ε Y k) (rest x _ (cons u (cons (shift a) (raise w)))) = _
  rw [rest, merge, map_sub]
  rfl

theorem prism_merge (a : i ⟶ j) (x : Row B X Y i) (w : Word j k) :
    prism ε (merge a x) k w = insertAt ε (a ≫ tail j) x k w -
      merge a (insertAt ε (tail i) x) k w + merge a (prism ε x) k w := by
  cases w with
  | nil =>
    have e : merge a (prism ε x) _ (nil _) = merge a (insertAt ε (tail i) x) _ (nil _) := by
      rw [merge, merge, prism]
    rw [e, sub_add_cancel, prism]
    rfl
  | cons b w =>
    rw [merge, merge, prism, prism]
    have e : prefixRow b (merge a x) = prefixRow (a ≫ b) x := rfl
    rw [e, ← add_sub_assoc, sub_add_cancel]
    rfl

theorem prism_rest (hε : ε 1 = 1) (x : Row B X Y i) (w : Word i j) :
    prism ε (rest x) j w + rest (prism ε x) j w = x j w := by
  induction w with
  | nil i =>
    rw [prism, rest, add_zero]
    funext m n
    change (rest x _ (cons (tail i) (nil _))) m n ≫ lowerLin ε Y n i = _
    rw [rest, merge, rest, sub_zero]
    change (x i (nil i) m n ≫ op B Y n (tail i)) ≫ lowerLin ε Y n i = _
    rw [Category.assoc, lower_section ε hε, Category.comp_id]
  | @cons i j k a w ih =>
    have e : prefixRow a (rest x) = merge a x - rest (prefixRow a x) := by
      funext l v; rw [prefixRow, rest]; rfl
    have f : prefixRow a (prism ε x) = prefixRow a (insertAt ε (tail i) x) -
        prism ε (prefixRow a x) := by
      funext l v; rw [prefixRow, prism]; rfl
    rw [prism, insert_rest, tail_shift, e, prism_sub, Pi.sub_apply, Pi.sub_apply,
      prism_merge, rest, rest, f, rest_sub, Pi.sub_apply, Pi.sub_apply]
    have z := ih (prefixRow a x)
    change _ = x k (cons a w) at z
    rw [← z]
    abel

theorem prism_front (x : Rows B X Y) (w : Word i j) :
    prism ε (front x i) j w = stretch ε (x (T i)) j w -
      front (fun h => prism ε (x h)) i j w := by
  cases w with
  | nil => rw [prism, front, sub_zero]; rfl
  | cons => rw [prism]; rfl

/-- On every nonempty string, the two alternating composites sum to
the identity. At length zero the residual map is evaluation at the vertex. -/
theorem contract (hε : ε 1 = 1) (x : Rows B X Y) (a : i ⟶ j) (w : Word j k) :
    hor (K ε x) i k (cons a w) + K ε (hor x) i k (cons a w) = x i k (cons a w) := by
  have g : insertAt ε (head i) (front x ⦋0⦌) = stretch ε (x (T i)) := rfl
  have z := prism_rest ε hε (x i) (cons a w)
  rw [← z]
  simp only [hor, K, Pi.sub_apply, insert_sub, prism_sub, rest_sub, g,
    prism_front, insert_rest, head_shift, front]
  abel

theorem vertex (hε : ε 1 = 1) (x : Rows B X Y) (i : SimplexCategory) :
    K ε (hor x) i i (nil i) = x i i (nil i) -
      post (leaveLin ε Y ≫ unitAt B Y i) (x ⦋0⦌ ⦋0⦌ (nil _)) := by
  have h : insertAt ε (head i) (rest (x ⦋0⦌)) i (nil i) =
      post (leaveLin ε Y ≫ unitAt B Y i) (x ⦋0⦌ ⦋0⦌ (nil _)) := by
    funext m n
    change (rest (x _) _ (cons (head i) (nil _))) m n ≫ lowerLin ε Y n i = _
    rw [rest, merge, rest, sub_zero]
    change (x _ _ (nil _) m n ≫ op B Y n (head i)) ≫ lowerLin ε Y n i = _
    rw [Category.assoc, head_eval]
    rfl
  have g : insertAt ε (head i) (front x ⦋0⦌) = stretch ε (x (T i)) := rfl
  have z := prism_rest ε hε (x i) (nil i)
  rw [rest, add_zero] at z
  simp only [K, hor, Pi.sub_apply, insert_sub, prism_sub, prism_front, front, h, g, z]
  abel

theorem prism_normal {x : Row B X Y i} (h : Normal x) : Normal (prism ε x) := by
  intro j w d
  induction d with
  | @first i j w =>
    have z : prism ε (0 : Row B X Y i) = 0 := by
      have e := prism_sub ε (0 : Row B X Y i) 0
      rwa [sub_zero, sub_self] at e
    rw [prism, normal_id h, z, Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact (congrArg (post (discard ε Y j)) (h (.later (tail i) (raise_deg (.first w))))).trans
      (map_zero _)
  | @later i j k a w d ih =>
    rw [prism, ih (normal_prefix a h), sub_zero]
    exact (congrArg (post (discard ε Y k)) (h (.later (tail i) (raise_deg (.later a d))))).trans
      (map_zero _)

theorem K_normal {x : Rows B X Y} (h : ∀ i, Normal (x i)) (i : SimplexCategory) :
    Normal (K ε x i) := by
  intro j w d
  change insertAt ε (head i) (x _) j w - prism ε (x i) j w = 0
  rw [prism_normal ε (h i) d, sub_zero]
  exact (congrArg (post (discard ε Y j)) (h _ (.later (head i) (raise_deg d)))).trans
    (map_zero _)

end
end GLCAmitsurWord
