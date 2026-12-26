import GLCAmitsurBarLinearPrism

/-! Composable strings of actual simplex operators, in every length.
On tensor generators the first face drops an arrow. The last face
acts by the coefficient functor. The other faces compose neighbors. -/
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

inductive Word : SimplexCategory → SimplexCategory → Type
  | nil (i) : Word i i
  | cons {i j k} (a : i ⟶ j) (w : Word j k) : Word i k

open Word

def len : ∀ {i j}, Word i j → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ w => len w + 1

def comp : ∀ {i j}, Word i j → (i ⟶ j)
  | _, _, nil i => 𝟙 i
  | _, _, cons a w => a ≫ comp w

def raise : ∀ {i j}, Word i j → Word (T i) (T j)
  | _, _, nil i => nil (T i)
  | _, _, cons a w => cons (shift a) (raise w)

inductive Deg : ∀ {i j}, Word i j → Prop
  | first {i j} (w : Word i j) : Deg (cons (𝟙 i) w)
  | later {i j k} (a : i ⟶ j) {w : Word j k} (h : Deg w) : Deg (cons a w)

theorem raise_deg {w : Word i j} (h : Deg w) : Deg (raise w) := by
  induction h with
  | first w => rw [raise, shift_id]; exact .first _
  | later a _ ih => exact .later (shift a) ih

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

abbrev Row (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A)
    (i : SimplexCategory) := ∀ j, Word i j → Entries X (stage B Y j)

abbrev Rows (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A) :=
  ∀ i, Row B X Y i

def prefixRow (a : i ⟶ j) (x : Row B X Y i) : Row B X Y j :=
  fun _ w => x _ (cons a w)

/-- The first summand after deletion of the initial face. -/
def merge (a : i ⟶ j) (x : Row B X Y i) : Row B X Y j
  | _, nil _ => post ((diagramOf B Y).map a) (x i (nil i))
  | _, cons b w => x _ (cons (a ≫ b) w)

/-- Alternating faces numbered 1 through n, starting with a plus. -/
def rest : ∀ {i}, Row B X Y i → Row B X Y i
  | _, _, _, nil _ => 0
  | _, x, _, cons a w => merge a x _ w - rest (prefixRow a x) _ w

def front (x : Rows B X Y) : Rows B X Y
  | _, _, nil _ => 0
  | _, _, cons _ w => x _ _ w

def hor (x : Rows B X Y) : Rows B X Y := fun i => front x i - rest (x i)

theorem rest_sub (x y : Row B X Y i) : rest (x - y) = rest x - rest y := by
  funext j w
  induction w with
  | nil => simp [rest]
  | cons a w ih =>
    have e : merge a (x-y) = merge a x - merge a y := by
      funext k v
      cases v <;> simp [merge]
    rw [rest, Pi.sub_apply, Pi.sub_apply, rest, rest, e]
    have f : prefixRow a (x-y) = prefixRow a x - prefixRow a y := rfl
    rw [f, ih]
    simp only [Pi.sub_apply]
    abel

theorem rest_merge (a : i ⟶ j) (x : Row B X Y i) : rest (merge a x) = merge a (rest x) := by
  funext k w
  cases w with
  | nil => simp [merge, rest]
  | cons b w =>
    have e : merge b (merge a x) = merge (a ≫ b) x := by
      funext l v
      cases v with
      | nil =>
        funext m n
        simp only [merge, post, LinearMap.coe_mk, AddHom.coe_mk, Functor.map_comp,
          HomologicalComplex.comp_f, Category.assoc]
      | cons => simp only [merge, Category.assoc]
    rw [rest, e]
    conv_rhs => rw [merge, rest]
    rfl

theorem rest_sq (x : Row B X Y i) : rest (rest x) = 0 := by
  funext j w
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : prefixRow a (rest x) = merge a x - rest (prefixRow a x) := by
      funext k v; rw [prefixRow, rest]; rfl
    rw [rest, e, rest_sub, rest_merge]
    simp only [Pi.sub_apply, ih, Pi.zero_apply, sub_zero, sub_self]

theorem hor_sq (x : Rows B X Y) : hor (hor x) = 0 := by
  funext i j w
  cases w with
  | nil => simp [hor, front, rest]
  | cons a w =>
    have e : merge a (front x _) = front x _ := by
      funext k v; cases v <;> simp [merge, front]
    have f : prefixRow a (front x _) = x _ := rfl
    simp only [hor, Pi.sub_apply, front, rest_sub, rest_sq]
    rw [rest, e, f]
    cases w <;> simp [front]

def Normal (x : Row B X Y i) : Prop := ∀ {j} {w : Word i j}, Deg w → x j w = 0

theorem normal_prefix (a : i ⟶ j) {x : Row B X Y i} (h : Normal x) :
    Normal (prefixRow a x) := fun z => h (.later a z)

theorem normal_id {x : Row B X Y i} (h : Normal x) : prefixRow (𝟙 i) x = 0 := by
  funext k w
  exact h (.first w)

theorem rest_zero : rest (0 : Row B X Y i) = 0 := by
  have e := rest_sub (0 : Row B X Y i) 0
  rwa [sub_zero, sub_self] at e

theorem rest_id {x : Row B X Y i} (h : Normal x) (w : Word i j) :
    rest x j (cons (𝟙 i) w) = x j w := by
  rw [rest, normal_id h, rest_zero, Pi.zero_apply, Pi.zero_apply, sub_zero]
  cases w with
  | nil =>
    funext m n
    simp [merge, post]
  | cons => simp [merge]

theorem rest_later {x : Row B X Y i} (h : Normal x) (a : i ⟶ j) {w : Word j k}
    (d : Deg w) : rest x k (cons a w) = 0 := by
  induction d generalizing i with
  | first w =>
    rw [rest, rest_id (normal_prefix a h), merge, Category.comp_id]
    exact sub_self _
  | later b d ih =>
    rw [rest, merge, h (.later _ d), ih (normal_prefix a h), sub_self]

theorem hor_normal {x : Rows B X Y} (h : ∀ i, Normal (x i)) (i : SimplexCategory) :
    Normal (hor x i) := by
  intro j w d
  cases d with
  | first w =>
    simp only [hor, Pi.sub_apply, front, rest_id (h _), sub_self]
  | later a d =>
    change x _ _ _ - rest (x _) _ (cons a _) = 0
    rw [h _ d, rest_later (h _) a d, sub_self]

end
end GLCAmitsurWord
