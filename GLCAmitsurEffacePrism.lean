import GLCAmitsurEffaceSlot

/-! A relative version of GLCAmitsurWordPrism. Moving the fresh
slot changes the codomain of every prism term. -/
open CategoryTheory Simplicial
namespace GLCAmitsurEfface
open GLCAmitsurWord GLCAmitsurWord.Word
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}

def eff_stretch (x : Row B X Y (T i)) : Row B X (big B Y) i :=
  fun j w => post (move B Y j) (x _ (raise w))

def eff_insertAt (u : l ⟶ T i) (x : Row B X Y l) : Row B X (big B Y) i :=
  eff_stretch (prefixRow u x)

def eff_prism : ∀ {i}, Row B X Y i → Row B X (big B Y) i
  | i, x, _, nil _ => eff_insertAt (tail i) x _ (nil i)
  | i, x, _, cons a w => eff_insertAt (tail i) x _ (cons a w) - eff_prism (prefixRow a x) _ w

def eff_K (x : Rows B X Y) : Rows B X (big B Y) :=
  fun i => eff_insertAt (head i) (x ⦋0⦌) - eff_prism (x i)

theorem eff_stretch_rest (x : Row B X Y (T i)) :
    eff_stretch (rest x) = rest (eff_stretch x) := by
  funext j w
  induction w with
  | nil => simp [eff_stretch, raise, rest]
  | cons a w ih =>
    have e : eff_stretch (merge (shift a) x) = merge a (eff_stretch x) := by
      funext k v
      cases v with
      | nil =>
        funext m n
        simp only [eff_stretch, merge, post, LinearMap.coe_mk, AddHom.coe_mk, raise, move,
          Category.assoc]
        exact congrArg (fun f => x _ (nil _) m n ≫ f) (route_natural B Y n a).symm
      | cons => simp only [eff_stretch, raise, merge, shift_comp]
    have z : prefixRow a (eff_stretch x) = eff_stretch (prefixRow (shift a) x) := rfl
    conv_rhs => rw [rest, ← e, z, ← ih]
    simp only [eff_stretch, raise, rest, map_sub]

theorem eff_insert_sub (u : l ⟶ T i) (x y : Row B X Y l) :
    eff_insertAt u (x - y) = eff_insertAt u x - eff_insertAt u y := by
  funext j w
  exact map_sub (post (move B Y j)) _ _

theorem eff_prism_sub (x y : Row B X Y i) :
    eff_prism (x - y) = eff_prism x - eff_prism y := by
  funext j w
  induction w with
  | nil => simp only [eff_prism, eff_insert_sub, Pi.sub_apply]
  | cons a w ih =>
    have e : prefixRow a (x-y) = prefixRow a x - prefixRow a y := rfl
    simp only [eff_prism, eff_insert_sub, e, ih, Pi.sub_apply]
    abel

theorem eff_insert_rest (u : l ⟶ T i) (x : Row B X Y l) (a : i ⟶ j) (w : Word j k) :
    eff_insertAt u (rest x) k (cons a w) =
      eff_insertAt (u ≫ shift a) x k w - rest (eff_insertAt u x) k (cons a w) := by
  unfold eff_insertAt
  rw [← eff_stretch_rest]
  change post (move B Y k) (rest x _ (cons u (cons (shift a) (raise w)))) = _
  rw [rest, merge, map_sub]
  rfl

theorem eff_prism_merge (a : i ⟶ j) (x : Row B X Y i) (w : Word j k) :
    eff_prism (merge a x) k w = eff_insertAt (a ≫ tail j) x k w -
      merge a (eff_insertAt (tail i) x) k w + merge a (eff_prism x) k w := by
  cases w with
  | nil =>
    have e : merge a (eff_prism x) _ (nil _) = merge a (eff_insertAt (tail i) x) _ (nil _) := by
      rw [merge, merge, eff_prism]
    rw [e, sub_add_cancel, eff_prism]
    rfl
  | cons b w =>
    rw [merge, merge, eff_prism, eff_prism]
    have e : prefixRow b (merge a x) = prefixRow (a ≫ b) x := rfl
    rw [e, ← add_sub_assoc, sub_add_cancel]
    rfl

theorem eff_prism_rest (x : Row B X Y i) (w : Word i j) :
    eff_prism (rest x) j w + rest (eff_prism x) j w = post (tensorMap B (inc B Y) j) (x j w) := by
  induction w with
  | nil i =>
    rw [eff_prism, rest, add_zero]
    funext m n
    change (rest x _ (cons (tail i) (nil _))) m n ≫ route B Y i n = _
    rw [rest, merge, rest, sub_zero]
    change (x i (nil i) m n ≫ op B Y n (tail i)) ≫ route B Y i n = _
    rw [Category.assoc, route_tail]
    rfl
  | @cons i j k a w ih =>
    have e : prefixRow a (rest x) = merge a x - rest (prefixRow a x) := by
      funext l v; rw [prefixRow, rest]; rfl
    have f : prefixRow a (eff_prism x) = prefixRow a (eff_insertAt (tail i) x) -
        eff_prism (prefixRow a x) := by
      funext l v; rw [prefixRow, eff_prism]; rfl
    rw [eff_prism, eff_insert_rest, tail_shift, e, eff_prism_sub, Pi.sub_apply, Pi.sub_apply,
      eff_prism_merge, rest, rest, f, rest_sub, Pi.sub_apply, Pi.sub_apply]
    have z := ih (prefixRow a x)
    change _ = post (tensorMap B (inc B Y) k) (x k (cons a w)) at z
    rw [← z]
    abel

theorem eff_prism_front (x : Rows B X Y) (w : Word i j) :
    eff_prism (front x i) j w = eff_stretch (x (T i)) j w -
      front (fun h => eff_prism (x h)) i j w := by
  cases w with
  | nil => rw [eff_prism, front, sub_zero]; rfl
  | cons => rw [eff_prism]; rfl

/-- On every nonempty string, the two alternating composites sum to
the map to the enlarged coefficient complex. At length zero the residual map is evaluation at the eff_vertex. -/
theorem eff_contract (x : Rows B X Y) (a : i ⟶ j) (w : Word j k) :
    hor (eff_K x) i k (cons a w) + eff_K (hor x) i k (cons a w) = post (tensorMap B (inc B Y) k) (x i k (cons a w)) := by
  have g : eff_insertAt (head i) (front x ⦋0⦌) = eff_stretch (x (T i)) := rfl
  have z := eff_prism_rest (x i) (cons a w)
  rw [← z]
  simp only [hor, eff_K, Pi.sub_apply, eff_insert_sub, eff_prism_sub, rest_sub, g,
    eff_prism_front, eff_insert_rest, head_shift, front]
  abel

theorem eff_vertex (x : Rows B X Y) (i : SimplexCategory) :
    eff_K (hor x) i i (nil i) = post (tensorMap B (inc B Y) i) (x i i (nil i)) -
      post (unitAt B (big B Y) i) (x ⦋0⦌ ⦋0⦌ (nil _)) := by
  have h : eff_insertAt (head i) (rest (x ⦋0⦌)) i (nil i) =
      post (unitAt B (big B Y) i) (x ⦋0⦌ ⦋0⦌ (nil _)) := by
    funext m n
    change (rest (x _) _ (cons (head i) (nil _))) m n ≫ route B Y i n = _
    rw [rest, merge, rest, sub_zero]
    change (x _ _ (nil _) m n ≫ op B Y n (head i)) ≫ route B Y i n = _
    rw [Category.assoc, route_head]
    rfl
  have g : eff_insertAt (head i) (front x ⦋0⦌) = eff_stretch (x (T i)) := rfl
  have z := eff_prism_rest (x i) (nil i)
  rw [rest, add_zero] at z
  simp only [eff_K, hor, Pi.sub_apply, eff_insert_sub, eff_prism_sub, eff_prism_front, front, h, g, z]
  abel

theorem eff_prism_normal {x : Row B X Y i} (h : Normal x) : Normal (eff_prism x) := by
  intro j w d
  induction d with
  | @first i j w =>
    have z : eff_prism (0 : Row B X Y i) = 0 := by
      have e := eff_prism_sub (0 : Row B X Y i) 0
      rwa [sub_zero, sub_self] at e
    rw [eff_prism, normal_id h, z, Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact (congrArg (post (move B Y j)) (h (.later (tail i) (raise_deg (.first w))))).trans
      (map_zero _)
  | @later i j k a w d ih =>
    rw [eff_prism, ih (normal_prefix a h), sub_zero]
    exact (congrArg (post (move B Y k)) (h (.later (tail i) (raise_deg (.later a d))))).trans
      (map_zero _)

theorem eff_K_normal {x : Rows B X Y} (h : ∀ i, Normal (x i)) (i : SimplexCategory) :
    Normal (eff_K x i) := by
  intro j w d
  change eff_insertAt (head i) (x _) j w - eff_prism (x i) j w = 0
  rw [eff_prism_normal (h i) d, sub_zero]
  exact (congrArg (post (move B Y j)) (h _ (.later (head i) (raise_deg d)))).trans
    (map_zero _)


end
end GLCAmitsurEfface
