import GLCAmitsurCupLaw

/-! Strict associativity of the convolution on all normalized words.
Match ordered cuts by peeling the left end of the earliest word.
For a nonempty first piece, the two later parities add. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWordDG
open GLCAmitsurWord GLCAmitsurCup GLCAmitsurBarCycles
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



theorem dot_assoc {q : ℤ} (p : ℤ) {x : Entries X Y} (h : Supported q x)
    (y : Entries Y Z) (z : Entries Z U) :
    dot (p+q) (dot q x y) z = dot q x (dot p y z) := by
  funext m n
  simp only [dot,Category.assoc]
  by_cases e : 0 ≤ (m : ℤ)+q
  · rw [show ((m : ℤ)+(p+q)).toNat = (↑((m : ℤ)+q).toNat + p).toNat by omega]
  · rw [h m _ (by omega),Limits.zero_comp,Limits.zero_comp]

theorem slot_triple (p q : ℤ) (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l)
    {x : Entries (stage B X i) (stage B Y j)} {y : Entries (stage B Y j) (stage B Z k)}
    {z : Entries (stage B Z k) (stage B U l)}
    (hx : x ∈ along (tensorActions B X) (tensorActions B Y) a)
    (hy : y ∈ along (tensorActions B Y) (tensorActions B Z) b)
    (hz : z ∈ along (tensorActions B Z) (tensorActions B U) c)
    (h : Supported q x) (s) (m n : ℕ) :
    ((tensorActions B X).act i s).f m ≫ dot (p+q) (dot q x y) z m n =
      dot q x (dot p y z) m n ≫ ((tensorActions B U).act l
        (changeOf A B c (changeOf A B b (changeOf A B a s)))).f n := by
  have e := (along_iff _ _ _ _).mp (dot_slot q a (b ≫ c) hx (dot_slot p b c hy hz)) s m n
  rw [change_comp,change_comp] at e
  rw [dot_assoc p h]
  exact e

theorem cuts_head {q : ℤ} (r : Bool) (p : ℤ) (z : Maps B Z U)
    {x : Entries X Y} (hx : Supported q x) (y : Row B Y Z i) (w : Word i j) :
    cuts r z (p+q) (headDot q x y) j w =
      dot q x (cuts r z p y j w) := by
  induction w generalizing p with
  | nil => exact dot_assoc p hx _ _
  | @cons i j k a w ih =>
    have t : prefixRow a (headDot q x y) = headDot q x (prefixRow a y) := rfl
    rw [cuts,t,show p+q-1 = p-1+q by omega,ih]
    cases r <;> simp only [cuts,headDot,dot_assoc _ hx,dot_add,sg,if_true,
      Bool.false_eq_true,if_false,dot_neg]

theorem ordered (r s : Bool) (p : ℤ) {q : ℤ} (z : Maps B Z U)
    (y : Maps B Y Z) {x : Row B X Y i} (hx : Fits q x) (w : Word i j) :
    cuts r z (p+q) (cuts s y q x) j w =
      cuts (xor r s) (cup r p z y) q x j w := by
  induction w generalizing q with
  | nil i =>
    have h : Supported q (x i (nil i)) := by simpa [len] using hx i (nil i)
    exact dot_assoc p h _ _
  | @cons i j k a w ih =>
    have h : Supported q (x i (nil i)) := by simpa [len] using hx i (nil i)
    rw [cuts,prefix_cuts,cuts_add,Pi.add_apply,Pi.add_apply,cuts,dot_assoc _ h]
    have u : cuts r z (p+q-1) (headDot q (x i (nil i)) (prefixRow a (y i))) k w =
        dot q (x i (nil i)) (cuts r z (p-1) (prefixRow a (y i)) k w) := by
      rw [show p+q-1 = p-1+q by omega,cuts_head _ _ _ h]
    rw [u,show p+q-1 = p+(q-1) by omega]
    have e := ih (prefix_fits hx a)
    cases r <;> cases s <;> simp [sg,cuts_neg,e,cuts,cup,dot_add,dot_neg] <;> abel

theorem assoc {r p q : ℤ} (z : Maps B Z U) (y : Maps B Y Z)
    {x : Maps B X Y} (hx : Admissible q x) :
    cup (oddD r) (p+q) z (cup (oddD p) q y x) =
      cup (oddD (r+p)) q (cup (oddD r) p z y) x := by
  rw [GLCAmitsurCup.parity]
  funext i j w
  exact ordered (oddD r) (oddD p) p z y (x := x i) (hx.2.2 i) w

theorem convolution_assoc {r p q : ℤ}
    (z : productPart B Z U r) (y : productPart B Y Z p) (x : productPart B X Y q) :
    (convolution B X Z U r (p+q) z (convolution B X Y Z p q y x)).val =
      (convolution B X Y U (r+p) q (convolution B Y Z U r p z y) x).val :=
  assoc (r := r) (p := p) z.val y.val (x := x.val) x.property

end
end GLCAmitsurWordDG
