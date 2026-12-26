import GLCAmitsurWordNatural

/-! Composition at a word cut. The intermediate degree is uniquely
specified by the degree of the earlier entry. A negative intermediate
index gives zero by support. -/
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


def sg {M : Type*} [Neg M] (p : Bool) (x : M) := if p then -x else x

def dot (q : ℤ) (x : Entries X Y) (y : Entries Y Z) : Entries X Z :=
  fun m n => x m (m+q).toNat ≫ y (m+q).toNat n

variable (q : ℤ)

@[simp] theorem dot_zero (x : Entries X Y) : dot q x (0 : Entries Y Z) = 0 := by
  funext m n; simp [dot]

@[simp] theorem zero_dot (y : Entries Y Z) : dot q (0 : Entries X Y) y = 0 := by
  funext m n; simp [dot]

theorem dot_add (x : Entries X Y) (y z : Entries Y Z) :
    dot q x (y+z) = dot q x y + dot q x z := by
  funext m n; simp [dot,Preadditive.comp_add]

theorem add_dot (x z : Entries X Y) (y : Entries Y Z) :
    dot q (x+z) y = dot q x y + dot q z y := by
  funext m n; simp [dot,Preadditive.add_comp]

theorem dot_sub (x : Entries X Y) (y z : Entries Y Z) :
    dot q x (y-z) = dot q x y - dot q x z := by
  funext m n; simp [dot,Preadditive.comp_sub]

theorem sub_dot (x z : Entries X Y) (y : Entries Y Z) :
    dot q (x-z) y = dot q x y - dot q z y := by
  funext m n; simp [dot,Preadditive.sub_comp]

theorem dot_neg (x : Entries X Y) (y : Entries Y Z) :
    dot q x (-y) = -dot q x y := by
  simpa using dot_sub q x 0 y

theorem neg_dot (x : Entries X Y) (y : Entries Y Z) :
    dot q (-x) y = -dot q x y := by
  simpa using sub_dot q 0 x y

theorem dot_pre (x : Entries X Y) (y : Entries U Z) (a : Y ⟶ U) :
    dot q x (pre a y) = dot q (post a x) y := by
  funext m n; exact (Category.assoc _ _ _).symm

theorem dot_post (x : Entries X Y) (y : Entries Y Z) (a : Z ⟶ U) :
    dot q x (post a y) = post a (dot q x y) := by
  funext m n; exact (Category.assoc _ _ _).symm

theorem pre_dot (x : Entries X Y) (y : Entries Y Z) (a : U ⟶ X) :
    pre a (dot q x y) = dot q (pre a x) y := by
  funext m n; simp [pre,dot,Category.assoc]

theorem dot_support {p : ℤ} {x : Entries X Y} {y : Entries Y Z}
    (h : Supported q x) (g : Supported p y) : Supported (p+q) (dot q x y) := by
  intro m n e
  by_cases u : (m:ℤ)+q = (m+q).toNat
  · rw [dot,g _ _ (by omega), Limits.comp_zero]
  · rw [dot,h _ _ u,Limits.zero_comp]

theorem dot_slot (a : i ⟶ j) (b : j ⟶ k)
    {x : Entries (stage B X i) (stage B Y j)} {y : Entries (stage B Y j) (stage B Z k)}
    (h : x ∈ along (tensorActions B X) (tensorActions B Y) a)
    (g : y ∈ along (tensorActions B Y) (tensorActions B Z) b) :
    dot q x y ∈ along (tensorActions B X) (tensorActions B Z) (a ≫ b) := by
  rw [along_iff] at h g ⊢
  intro c m n
  rw [dot,← Category.assoc,h,Category.assoc,g,← Category.assoc,change_comp]

theorem dot_vertical (p r : Bool) {x : Entries X Y} (h : Supported q x) (y : Entries Y Z) :
    vertical (xor p r) (dot q x y) =
    dot q x (vertical p y) + sg p (dot (q+1) (vertical r x) y) := by
  funext m n
  have e : (↑(m+1 : ℕ) + q).toNat = (m + (q+1)).toNat := by omega
  have c : x m (m+q).toNat ≫ Y.d (m+q).toNat ((m+q).toNat+1) ≫ y ((m+q).toNat+1) n =
      x m ((m+(q+1)).toNat-1) ≫ Y.d ((m+(q+1)).toNat-1) (m+(q+1)).toNat ≫
        y (m+(q+1)).toNat n := by
    by_cases b : 0 ≤ (m:ℤ)+q
    · rw [show (m+(q+1)).toNat = (m+q).toNat+1 by omega, Nat.add_sub_cancel]
    · rw [h m _ (by omega),h m _ (by omega),Limits.zero_comp,Limits.zero_comp]
  cases p <;> cases r <;> simp [vertical,dot,sg,Preadditive.comp_add,Preadditive.add_comp,
    Category.assoc,c] <;> rw [e] <;> abel

end
end GLCAmitsurCup
