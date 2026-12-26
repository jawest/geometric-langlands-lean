import GLCAmitsurCupEntry

/-! All cuts of a finite word. Each extra arrow of the earlier
factor contributes the parity of the later total degree. -/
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



def cuts (p : Bool) (y : Maps B Y Z) :
    ∀ {i}, ℤ → Row B X Y i → Row B X Z i
  | i, q, x, _, nil _ => dot q (x i (nil i)) (y i i (nil i))
  | i, q, x, _, cons a w =>
    dot q (x i (nil i)) (y i _ (cons a w)) +
      sg p (cuts p y (q-1) (prefixRow a x) _ w)

variable (p : Bool) (q : ℤ) (y : Maps B Y Z)

theorem cuts_sub (x v : Row B X Y i) :
    cuts p y q (x-v) = cuts p y q x - cuts p y q v := by
  funext j w
  induction w generalizing q with
  | nil => simp [cuts,sub_dot]
  | cons a w ih =>
    have e : prefixRow a (x-v) = prefixRow a x - prefixRow a v := rfl
    cases p <;> simp [cuts,e,ih,sub_dot,sg] <;> abel

theorem cuts_neg (x : Row B X Y i) :
    cuts p y q (-x) = -cuts p y q x := by
  funext j w
  induction w generalizing q with
  | nil => simp [cuts,neg_dot]
  | cons a w ih =>
    have e : prefixRow a (-x) = -prefixRow a x := rfl
    cases p <;> simp [cuts,e,ih,neg_dot,sg] <;> abel

theorem cuts_zero : cuts p y q (0 : Row B X Y i) = 0 := by
  simpa using cuts_sub p q y (0 : Row B X Y i) 0

theorem cuts_normal (hy : ∀ i j w, Deg w → y i j w = 0)
    {x : Row B X Y i} (hx : Normal x) : Normal (cuts p y q x) := by
  intro j w h
  induction h generalizing q with
  | first w => simp [cuts,hy _ _ _ (.first w),normal_id hx,cuts_zero,sg]
  | later a h ih =>
    simp [cuts,hy _ _ _ (.later a h),ih _ (normal_prefix a hx),sg]

theorem cuts_fits {r : ℤ} (hy : ∀ i j w, Supported (r - len w) (y i j w))
    {x : Row B X Y i} (hx : Fits q x) : Fits (r+q) (cuts p y q x) := by
  intro j w
  have h : Supported q (x i (nil i)) := by simpa [len] using hx i (nil i)
  induction w generalizing q with
  | nil => simpa [len,cuts] using dot_support q h (hy _ _ (nil _))
  | cons a w ih =>
    intro m n e
    have t := dot_support q h (hy _ _ (cons a w)) m n (by omega)
    have z := ih _ (prefix_fits hx a) (by simpa [len] using prefix_fits hx a _ (nil _))
    rw [len] at e
    cases p <;> simp [cuts,sg,t,z m n (by omega)]

def slot (a : i ⟶ j) (x : Row B (stage B X i) Y j) : Prop :=
  ∀ k (w : Word j k), x k w ∈ along (tensorActions B X) (tensorActions B Y) (a ≫ comp w)

theorem slot_prefix {a : i ⟶ j} {x : Row B (stage B X i) Y j}
    (hx : slot a x) (b : j ⟶ k) : slot (a ≫ b) (prefixRow b x) := by
  intro l w
  simpa only [prefixRow,comp,Category.assoc] using hx _ (cons b w)

theorem cuts_slot (hy : Legal y) {a : i ⟶ j} {x : Row B (stage B X i) Y j}
    (hx : slot a x) : slot a (cuts p y q x) := by
  intro k w
  induction w generalizing q with
  | nil =>
    have h := hx _ (nil _)
    rw [comp,Category.comp_id] at h
    exact dot_slot q a _ h (hy _ _ (nil _))
  | @cons j k l b w ih =>
    have h := hx _ (nil _)
    rw [comp,Category.comp_id] at h
    rw [cuts]
    refine Submodule.add_mem _ (dot_slot q a _ h (hy _ _ (cons b w))) ?_
    have v := ih (q-1) (slot_prefix hx b)
    rw [Category.assoc] at v
    cases p
    · exact v
    · exact Submodule.neg_mem _ v

def cup (x : Maps B X Y) : Maps B X Z := fun i => cuts p y q (x i)

theorem init_slot {x : Maps B X Y} (hx : Legal x) (i) : slot (𝟙 i) (x i) := by
  intro k w
  rw [Category.id_comp]
  exact hx _ _ _

theorem cup_ok {p q : ℤ} {y : Maps B Y Z} {x : Maps B X Y}
    (hy : Admissible p y) (hx : Admissible q x) :
    Admissible (p+q) (cup (oddD p) q y x) := by
  refine ⟨?_, fun i _ _ d => cuts_normal _ q y hy.2.1 (fun {_ _} h => hx.2.1 i _ _ h) d,
    fun i => cuts_fits _ q y hy.2.2 (hx.2.2 i)⟩
  intro i j w
  simpa only [Category.id_comp] using cuts_slot (oddD p) q y hy.1 (init_slot hx.1 i) j w

end
end GLCAmitsurCup
