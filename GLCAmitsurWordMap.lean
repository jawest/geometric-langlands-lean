import GLCAmitsurWordPrism

/-! The product total differential uses vertical parity (total degree minus
word length) and the additional column sign. Its contraction is defined
on the same product without any finiteness assumption. -/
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


/-- The input bit is the parity of the total degree. -/
def axis (o : Bool) (n : ℕ) : Entries X Y →ₗ[A] Entries X Y :=
  (if n % 2 = 0 then vertical o else -vertical (!o))

theorem axis_step (o : Bool) (n : ℕ) :
    axis (X := X) (Y := Y) o (n+1) = -axis (!o) n := by
  unfold axis
  split_ifs <;> first | omega | simp

theorem axis_post (o : Bool) (n : ℕ) {Z : Complex A} (a : Y ⟶ Z) (x : Entries X Y) :
    axis o n (post a x) = post a (axis o n x) := by
  unfold axis
  split <;> simp [vert_post]

def signed (o : Bool) (x : Row B X Y i) : Row B X Y i :=
  fun j w => axis o (len w) (x j w)

def total (o : Bool) (x : Rows B X Y) : Rows B X Y :=
  fun i => hor x i + signed o (x i)

theorem rest_signed (o : Bool) (x : Row B X Y i) (w : Word i j) :
    rest (signed o x) j w = -signed (!o) (rest x) j w := by
  induction w generalizing o with
  | nil => simp [rest, signed]
  | @cons i j k a w ih =>
    have m : merge a (signed o x) k w = signed o (merge a x) k w := by
      cases w <;> simp [signed, merge, len, axis_post]
    have p : prefixRow a (signed o x) = -signed (!o) (prefixRow a x) := by
      funext l v; simp [prefixRow, signed, len, axis_step]
    have z : rest (-signed (!o) (prefixRow a x)) =
        -rest (signed (!o) (prefixRow a x)) := by
      simpa only [zero_sub, rest_zero] using
        rest_sub (0 : Row B X Y j) (signed (!o) (prefixRow a x))
    rw [rest, m, p, z, Pi.neg_apply, Pi.neg_apply, ih]
    simp only [signed, len, axis_step, rest, Bool.not_not, LinearMap.neg_apply, map_sub]
    abel

theorem total_sq (o : Bool) (x : Rows B X Y) : total (!o) (total o x) = 0 := by
  have z : hor (total o x) = fun i => hor (hor x) i +
      hor (fun j => signed o (x j)) i := by
    funext i j w
    have a : rest (hor x i + signed o (x i)) = rest (hor x i) + rest (signed o (x i)) := by
      have b := rest_sub (hor x i + signed o (x i)) (signed o (x i))
      rw [add_sub_cancel_right] at b
      exact (sub_eq_iff_eq_add.mp b.symm)
    simp only [hor, Pi.sub_apply] at *
    unfold total hor
    rw [a]
    cases w <;> simp [front] <;> abel
  funext i j w
  rw [total, z, hor_sq]
  have f : front (fun t => signed o (x t)) i j w = -signed (!o) (front x i) j w := by
    cases w <;> simp [front, signed, len, axis_step]
  have d : axis (!o) (len w) (axis o (len w) (x i j w)) = 0 := by
    unfold axis
    split <;> simp [vert_sq]
    simpa only [Bool.not_not] using vert_sq (!o) (x i j w)
  simp only [total, hor, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, f, rest_signed,
    signed, map_add, map_sub, d]
  abel

variable (ε : B →ₗ[A] A)

theorem len_raise (w : Word i j) : len (raise w) = len w := by
  induction w <;> simp_all [len, raise]

theorem insert_signed (o : Bool) (u : l ⟶ T i) (x : Row B X Y l) :
    insertAt ε u (signed o x) = -signed (!o) (insertAt ε u x) := by
  funext j w
  simp [insertAt, stretch, prefixRow, signed, len, len_raise, axis_step, axis_post]

theorem prism_signed (o : Bool) (x : Row B X Y i) :
    prism ε (signed o x) = -signed (!o) (prism ε x) := by
  funext j w
  induction w generalizing o with
  | nil => simp only [prism, insert_signed, Pi.neg_apply, signed]
  | @cons i j k a w ih =>
    have p : prefixRow a (signed o x) = -signed (!o) (prefixRow a x) := by
      funext l v; simp [prefixRow, signed, len, axis_step]
    have z : prism ε (-signed (!o) (prefixRow a x)) =
        -prism ε (signed (!o) (prefixRow a x)) := by
      have t := prism_sub ε (0 : Row B X Y j) 0
      rw [sub_zero, sub_self] at t
      simpa only [zero_sub, t] using
        prism_sub ε (0 : Row B X Y j) (signed (!o) (prefixRow a x))
    rw [prism, insert_signed, p, z]
    simp only [Pi.neg_apply, ih]
    simp only [Pi.neg_apply, signed, prism, len, axis_step, Bool.not_not,
      LinearMap.neg_apply, map_sub]
    abel

theorem K_signed (o : Bool) (x : Rows B X Y) :
    K ε (fun i => signed o (x i)) = fun i => -signed (!o) (K ε x i) := by
  funext i j w
  simp only [K, insert_signed, prism_signed, Pi.neg_apply, signed, Pi.sub_apply, map_sub]
  abel

theorem K_total (o : Bool) (x : Rows B X Y) :
    K ε (total o x) = fun i => K ε (hor x) i - signed (!o) (K ε x i) := by
  have z : K ε (hor x) = K ε (total o x) - K ε (fun i => signed o (x i)) := by
    have b : hor x = total o x - (fun i => signed o (x i)) := by
      funext i; exact (add_sub_cancel_right (hor x i) (signed o (x i))).symm
    conv_lhs => rw [b]
    funext i
    simp only [K, Pi.sub_apply, prism_sub, insert_sub]
    abel
  rw [K_signed] at z
  rw [eq_sub_iff_add_eq] at z
  rw [← z]
  funext i; exact (sub_eq_add_neg _ _).symm

theorem total_contract (hε : ε 1 = 1) (o : Bool) (x : Rows B X Y)
    (a : i ⟶ j) (w : Word j k) :
    total (!o) (K ε x) i k (cons a w) + K ε (total o x) i k (cons a w) =
      x i k (cons a w) := by
  rw [K_total]
  simp only [total, Pi.add_apply, Pi.sub_apply]
  rw [← contract ε hε x a w]
  abel

theorem total_vertex (hε : ε 1 = 1) (o : Bool) (x : Rows B X Y) (i : SimplexCategory) :
    total (!o) (K ε x) i i (nil i) + K ε (total o x) i i (nil i) = x i i (nil i) -
      post (leaveLin ε Y ≫ unitAt B Y i) (x ⦋0⦌ ⦋0⦌ (nil _)) := by
  rw [K_total, ← vertex ε hε x i]
  simp [total, hor, front, rest]

theorem total_normal (o : Bool) {x : Rows B X Y} (h : ∀ i, Normal (x i))
    (i : SimplexCategory) : Normal (total o x i) := by
  intro j w d
  simp only [total, Pi.add_apply, hor_normal h i d, signed, h i d, map_zero, add_zero]

abbrev Maps (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A) :=
  ∀ i j, Word i j → Entries (stage B X i) (stage B Y j)

def Legal (f : Maps B X Y) : Prop :=
  ∀ i j w, f i j w ∈ along (tensorActions B X) (tensorActions B Y) (comp w)

def readRows (f : Maps B X Y) : Rows B X Y :=
  fun i j w => pre (unitAt B X i) (f i j w)

def extendRows (x : Rows B X Y) : Maps B X Y :=
  fun i j w m n => prolong X Y (comp w) m n (x i j w m n)

theorem legal (x : Rows B X Y) : Legal (extendRows x) :=
  fun _ _ w => prolong_along (comp w) _

theorem read_extend (x : Rows B X Y) : readRows (extendRows x) = x := by
  funext i j w m n
  exact prolong_gen (comp w) (x i j w m n)

theorem extend_read {f : Maps B X Y} (h : Legal f) : extendRows (readRows f) = f := by
  funext i j w
  apply along_ext (comp w) (legal _ i j w) (h i j w)
  intro m n
  exact congrArg (fun r : Rows B X Y => r i j w m n) (read_extend (readRows f))

/-- The generator-coordinate first face really is precomposition at the
source. No algebra structure on the functional is used. -/
theorem first_face (f : Maps B X Y) (a : i ⟶ j) (w : Word j k) :
    front (readRows f) i k (cons a w) =
      pre (unitAt B X i) (pre ((diagramOf B X).map a) (f j k w)) := by
  funext m n
  change gen B X j m ≫ f j k w m n =
    gen B X i m ≫ (((diagramOf B X).map a).f m ≫ f j k w m n)
  rw [← Category.assoc, gen_op]

def mapK (f : Maps B X Y) : Maps B X Y := extendRows (K ε (readRows f))
def mapD (o : Bool) (f : Maps B X Y) : Maps B X Y := extendRows (total o (readRows f))

theorem mapD_sq (o : Bool) (f : Maps B X Y) : mapD (!o) (mapD o f) = 0 := by
  unfold mapD
  rw [read_extend, total_sq]
  funext i j w m n
  exact prolong_zero (comp w)

theorem map_contract (hε : ε 1 = 1) (o : Bool) {f : Maps B X Y} (h : Legal f)
    (a : i ⟶ j) (w : Word j k) :
    mapD (!o) (mapK ε f) i k (cons a w) + mapK ε (mapD o f) i k (cons a w) =
      f i k (cons a w) := by
  apply along_ext (comp (cons a w)) ((along _ _ _).add_mem
    (legal _ i k (cons a w)) (legal _ i k (cons a w))) (h i k (cons a w))
  intro m n
  rw [Pi.add_apply, Pi.add_apply, Preadditive.comp_add]
  change readRows (mapD (!o) (mapK ε f)) i k (cons a w) m n +
    readRows (mapK ε (mapD o f)) i k (cons a w) m n = readRows f i k (cons a w) m n
  simp only [mapD, mapK, read_extend]
  exact congrArg (fun z => z m n) (total_contract ε hε o (readRows f) a w)

/-- The existing three-column convention reverses the pair coordinate. -/
def low (f : Maps B X Y) : Raw (diagramOf B X) (diagramOf B Y) :=
  (fun i => f i i (nil i), fun i j a => f i j (cons a (nil j)),
    fun i _ k a b => -f i k (cons a (cons b (nil k))))


theorem low_legal {f : Maps B X Y} (h : Legal f) :
    low f ∈ compatible (tensorActions B X) (tensorActions B Y) := by
  refine ⟨fun i => h i i (nil i), ?_, ?_⟩
  · intro i j a
    simpa only [comp, Category.comp_id] using h i j (cons a (nil j))
  · intro i j k a b
    apply Submodule.neg_mem
    simpa only [comp, Category.comp_id] using h i k (cons a (cons b (nil k)))

theorem low_D (o : Bool) {f : Maps B X Y} (h : Legal f) :
    low (mapD o f) = GLCAmitsurBarTwo.total (diagramOf B X) (diagramOf B Y) o (low f) := by
  obtain ⟨u,v,z⟩ := low_legal (f := mapD o f) (legal _)
  obtain ⟨p,q,r⟩ := preserved _ _ o (low_legal h)
  have e : ∀ i j (w : Word i j), pre (unitAt B X i) (mapD o f i j w) =
      total o (readRows f) i j w := fun i j w =>
    congrArg (fun t : Rows B X Y => t i j w) (read_extend _)
  have g {i j : SimplexCategory} (a : i ⟶ j) :
      unitAt B X i ≫ (diagramOf B X).map a = unitAt B X j := by
    ext m : 1
    exact gen_op B X a m
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    apply along_ext _ (u i) (p i)
    intro m n
    change pre (unitAt B X i) (mapD o f i i (nil i)) m n =
      pre (unitAt B X i) (vertical o (f i i (nil i))) m n
    rw [e, ← vert_pre]
    simp [total, hor, signed, axis, readRows, front, rest, len]
  · funext i j a
    apply along_ext _ (v i j a) (q i j a)
    intro m n
    change pre (unitAt B X i) (mapD o f i j (cons a (nil j))) m n =
      pre (unitAt B X i) (pre ((diagramOf B X).map a) (f j j (nil j)) -
        post ((diagramOf B Y).map a) (f i i (nil i)) -
        vertical (!o) (f i j (cons a (nil j)))) m n
    rw [e, map_sub, map_sub, ← vert_pre]
    simp [total, hor, front, rest, merge, signed, axis, len, readRows, pre, post,
      ← Category.assoc, ← HomologicalComplex.comp_f, g]
    abel
  · funext i j k a b
    apply along_ext _ (z i j k a b) (r i j k a b)
    intro m n
    change pre (unitAt B X i) (-mapD o f i k (cons a (cons b (nil k)))) m n =
      pre (unitAt B X i) (vertical o (-f i k (cons a (cons b (nil k)))) -
        (pre ((diagramOf B X).map a) (f j k (cons b (nil k))) -
          f i k (cons (a ≫ b) (nil k)) +
          post ((diagramOf B Y).map b) (f i j (cons a (nil j))))) m n
    rw [map_neg, e, map_sub, map_add, map_sub, ← vert_pre, map_neg, map_neg]
    simp [total, hor, front, rest, merge, prefixRow, signed, axis, len, readRows, pre, post,
      ← Category.assoc, ← HomologicalComplex.comp_f, g]
    abel

def Fits (d : ℤ) (x : Row B X Y i) : Prop :=
  ∀ j (w : Word i j), Supported (d - len w) (x j w)

theorem prefix_fits {d : ℤ} {x : Row B X Y i} (h : Fits d x) (a : i ⟶ j) :
    Fits (d-1) (prefixRow a x) := by
  intro k w m n e
  exact h _ (cons a w) m n (by rw [len]; omega)

theorem rest_fits {d : ℤ} {x : Row B X Y i} (h : Fits d x) : Fits (d+1) (rest x) := by
  intro j w m n e
  induction w generalizing d with
  | nil => rfl
  | cons a w ih =>
    have z := ih (prefix_fits h a) (by rw [len] at e; omega)
    rw [rest, Pi.sub_apply, Pi.sub_apply, z, sub_zero]
    cases w with
    | nil =>
      simp only [len] at e
      change x _ (nil _) m n ≫ _ = _
      rw [h _ _ _ _ (by rw [len]; omega), Limits.zero_comp]
    | cons b v =>
      exact h _ (cons (a ≫ b) v) m n (by simp only [len] at *; omega)

theorem total_fits (o : Bool) {d : ℤ} {x : Rows B X Y} (h : ∀ i, Fits d (x i))
    (i : SimplexCategory) : Fits (d+1) (total o x i) := by
  intro j w m n e
  have z : front x i j w m n = 0 := by
    cases w with
    | nil => rfl
    | cons a v => exact h _ _ v m n (by rw [len] at e; omega)
  have y : signed o (x i) j w m n = 0 := by
    unfold signed axis
    split
    · exact vert_support o (h i j w) m n (by omega)
    · exact (congrArg Neg.neg (vert_support (!o) (h i j w) m n (by omega))).trans neg_zero
  simp only [total, hor, Pi.add_apply, Pi.sub_apply, y, z, rest_fits (h i) j w m n e,
    sub_zero, add_zero]

theorem insert_fits {d : ℤ} {x : Row B X Y l} (h : Fits d x) (u : l ⟶ T i) :
    Fits (d-1) (insertAt ε u x) := by
  intro j w m n e
  change x _ (cons u (raise w)) m n ≫ _ = _
  rw [h _ _ _ _ (by rw [len, len_raise]; omega), Limits.zero_comp]

theorem prism_fits {d : ℤ} {x : Row B X Y i} (h : Fits d x) : Fits (d-1) (prism ε x) := by
  intro j w m n e
  induction w generalizing d with
  | nil => exact insert_fits ε h (tail _) _ _ _ _ e
  | cons a w ih =>
    rw [prism, Pi.sub_apply, Pi.sub_apply, insert_fits ε h _ _ _ _ _ e,
      ih (prefix_fits h a) (by rw [len] at e; omega), sub_zero]

theorem K_fits {d : ℤ} {x : Rows B X Y} (h : ∀ i, Fits d (x i)) (i : SimplexCategory) :
    Fits (d-1) (K ε x i) := by
  intro j w m n e
  simp only [K, Pi.sub_apply, insert_fits ε (h _) (head i) j w m n e,
    prism_fits ε (h i) j w m n e, sub_zero]

/-- Normalized semilinear entries supported in total degree d. -/
def Admissible (d : ℤ) (f : Maps B X Y) : Prop :=
  Legal f ∧ (∀ i j (w : Word i j), Deg w → f i j w = 0) ∧
    ∀ i j (w : Word i j), Supported (d - len w) (f i j w)

theorem read_ok {d : ℤ} {f : Maps B X Y} (h : Admissible d f) :
    (∀ i, Normal (readRows f i)) ∧ ∀ i, Fits d (readRows f i) := by
  constructor
  · intro i j w z
    rw [readRows, h.2.1 i j w z, map_zero]
  · intro i j w m n e
    change _ ≫ f i j w m n = _
    rw [h.2.2 i j w m n e, Limits.comp_zero]

theorem extend_ok {d : ℤ} {x : Rows B X Y} (h : ∀ i, Normal (x i))
    (t : ∀ i, Fits d (x i)) : Admissible d (extendRows x) := by
  refine ⟨legal x, ?_, ?_⟩
  · intro i j w z
    funext m n
    simp only [extendRows, h i z, Pi.zero_apply, prolong_zero]
  · intro i j w m n e
    rw [extendRows, t i j w m n e, prolong_zero]

theorem mapD_ok {d : ℤ} {f : Maps B X Y} (h : Admissible d f) :
    Admissible (d+1) (mapD (decide (d%2 = 1)) f) :=
  extend_ok (total_normal _ (read_ok h).1) (total_fits _ (read_ok h).2)

theorem mapK_ok {d : ℤ} {f : Maps B X Y} (h : Admissible d f) :
    Admissible (d-1) (mapK ε f) :=
  extend_ok (K_normal ε (read_ok h).1) (K_fits ε (read_ok h).2)

def residual (f : Maps B X Y) : Maps B X Y
  | i, _, nil _ => fun m n => prolong X Y (𝟙 i) m n
      (post (leaveLin ε Y ≫ unitAt B Y i) (readRows f ⦋0⦌ ⦋0⦌ (nil _)) m n)
  | _, _, cons _ _ => 0

theorem homotopy (hε : ε 1 = 1) (o : Bool) {f : Maps B X Y} (h : Legal f) :
    mapD (!o) (mapK ε f) + mapK ε (mapD o f) = f - residual ε f := by
  funext i j w
  simp only [Pi.add_apply, Pi.sub_apply]
  cases w with
  | cons a w => rw [map_contract ε hε o h, residual, sub_zero]
  | nil i =>
    have b := prolong_along (B := B) (X := X) (Y := Y) (𝟙 i)
      (post (leaveLin ε Y ≫ unitAt B Y i) (readRows f ⦋0⦌ ⦋0⦌ (nil _)))
    apply along_ext (𝟙 i) ((along _ _ _).add_mem
      (legal _ i i (nil i)) (legal _ i i (nil i))) ((along _ _ _).sub_mem (h i i (nil i)) b)
    intro m n
    rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Preadditive.comp_add,
      Preadditive.comp_sub, prolong_gen]
    change readRows (mapD (!o) (mapK ε f)) i i (nil i) m n +
      readRows (mapK ε (mapD o f)) i i (nil i) m n = _
    simp only [mapD, mapK, read_extend]
    exact congrArg (fun z => z m n) (total_vertex ε hε o (readRows f) i)

end
end GLCAmitsurWord
