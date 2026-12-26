import GLCAmitsurWordMap

/-! The strict Hom complex and normalized product total as actual
ℤ-indexed complexes. All total entries are semilinear along their word.
The product is literal, including over unbounded input degrees. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWord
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
variable {X Y : Complex A}


def readL : Maps B X Y →ₗ[A] Rows B X Y where
  toFun := readRows
  map_add' x y := by funext i j w; exact map_add (pre (unitAt B X i)) _ _
  map_smul' c x := by funext i j w; exact map_smul (pre (unitAt B X i)) _ _

def extendL : Rows B X Y →ₗ[A] Maps B X Y where
  toFun := extendRows
  map_add' x y := by
    have h : Legal (extendRows x + extendRows y) :=
      fun i j w => Submodule.add_mem _ (legal x i j w) (legal y i j w)
    have e : readRows (extendRows x + extendRows y) = x+y :=
      (map_add readL _ _).trans (congrArg₂ (· + ·) (read_extend x) (read_extend y))
    change extendRows (x+y) = _
    rw [← e, extend_read h]
  map_smul' c x := by
    have h : Legal (c • extendRows x) :=
      fun i j w => Submodule.smul_mem _ c (legal x i j w)
    have e : readRows (c • extendRows x) = c • x :=
      (map_smul readL _ _).trans (congrArg (c • ·) (read_extend x))
    change extendRows (c • x) = c • extendRows x
    rw [← e, extend_read h]

theorem rest_smul (c : A) (x : Row B X Y i) : rest (c • x) = c • rest x := by
  funext j w
  induction w with
  | nil => simp [rest]
  | cons a w ih =>
    have h : merge a (c • x) = c • merge a x := by
      funext k v; cases v <;> simp [merge]
    have e : prefixRow a (c • x) = c • prefixRow a x := rfl
    simp only [rest, e, ih, h, Pi.smul_apply, smul_sub]

def totalL (o : Bool) : Rows B X Y →ₗ[A] Rows B X Y where
  toFun := total o
  map_add' x y := by
    funext i j w
    have e := rest_sub (x i + y i) (y i)
    rw [add_sub_cancel_right] at e
    have h := sub_eq_iff_eq_add.mp e.symm
    have f : front (x+y) i j w = front x i j w + front y i j w := by
      cases w <;> simp [front]
    simp only [total, hor, signed, Pi.add_apply, Pi.sub_apply, f, h, map_add]
    abel
  map_smul' c x := by
    funext i j w
    have f : front (c • x) i j w = c • front x i j w := by cases w <;> simp [front]
    simp only [total, hor, signed, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      RingHom.id_apply, f, rest_smul, smul_sub, smul_add, map_smul]

variable (ε : B →ₗ[A] A)

theorem insert_smul (u : l ⟶ T i) (c : A) (x : Row B X Y l) :
    insertAt ε u (c • x) = c • insertAt ε u x := by
  funext j w
  exact map_smul (post (GLCAmitsurBarLinear.discard ε Y j)) _ _

theorem prism_smul (c : A) (x : Row B X Y i) : prism ε (c • x) = c • prism ε x := by
  funext j w
  induction w with
  | nil => simp only [prism, insert_smul, Pi.smul_apply]
  | cons a w ih =>
    have e : prefixRow a (c • x) = c • prefixRow a x := rfl
    simp only [prism, e, ih, insert_smul, Pi.smul_apply, smul_sub]

def KL : Rows B X Y →ₗ[A] Rows B X Y where
  toFun := K ε
  map_add' x y := by
    funext i
    have e := insert_sub ε (head i) (x ⦋0⦌ + y ⦋0⦌) (y ⦋0⦌)
    have h := prism_sub ε (x i + y i) (y i)
    rw [add_sub_cancel_right] at e h
    simp only [K, Pi.add_apply, sub_eq_iff_eq_add.mp e.symm, sub_eq_iff_eq_add.mp h.symm]
    abel
  map_smul' c x := by
    funext i
    simp only [K, Pi.smul_apply, RingHom.id_apply, insert_smul, prism_smul, smul_sub]

def oddD (d : ℤ) := decide (d%2 = 1)

theorem next_odd (d : ℤ) : oddD (d+1) = !oddD d := by
  unfold oddD
  by_cases h : d % 2 = 1
  · simp [h, show (d+1)%2 ≠ 1 by omega]
  · simp [h, show (d+1)%2 = 1 by omega]

variable (X Y)

def strictPart (d : ℤ) : Submodule A (Entries X Y) where
  carrier := {x | Supported d x}
  zero_mem' := by simp [Supported]
  add_mem' := by
    intro x y h k m n e
    simp [h m n e, k m n e]
  smul_mem' := by
    intro c x h m n e
    simp [h m n e]

def strictStep (d : ℤ) : strictPart X Y d →ₗ[A] strictPart X Y (d+1) :=
  (vertical (oddD d)).restrict (fun _ h => vert_support _ h)

def strictHom : CochainComplex (ModuleCat.{u} A) ℤ :=
  CochainComplex.of (fun d => ModuleCat.of A (strictPart X Y d))
    (fun d => ModuleCat.ofHom (strictStep X Y d)) (by
      intro d
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change vertical (oddD (d+1)) (vertical (oddD d) x.val) = 0
      rw [next_odd, vert_sq])

variable (B)

def productPart (d : ℤ) : Submodule A (Maps B X Y) where
  carrier := {x | Admissible d x}
  zero_mem' := ⟨fun _ _ _ => Submodule.zero_mem _, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨h,r,t⟩ ⟨h',r',t'⟩
    refine ⟨fun i j w => Submodule.add_mem _ (h i j w) (h' i j w), ?_, ?_⟩
    · intro i j w z; simp [r i j w z,r' i j w z]
    · intro i j w m n e; simp [t i j w m n e,t' i j w m n e]
  smul_mem' := by
    rintro c x ⟨h,r,t⟩
    refine ⟨fun i j w => Submodule.smul_mem _ c (h i j w), ?_, ?_⟩
    · intro i j w z; simp [r i j w z]
    · intro i j w m n e; simp [t i j w m n e]

def productStep (d : ℤ) : productPart B X Y d →ₗ[A] productPart B X Y (d+1) :=
  (extendL.comp ((totalL (oddD d)).comp readL)).restrict (fun _ h => mapD_ok h)

def productHom : CochainComplex (ModuleCat.{u} A) ℤ :=
  CochainComplex.of (fun d => ModuleCat.of A (productPart B X Y d))
    (fun d => ModuleCat.ofHom (productStep B X Y d)) (by
      intro d
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change mapD (oddD (d+1)) (mapD (oddD d) x.val) = 0
      rw [next_odd, mapD_sq])

variable {B X Y}

def down (d e : ℤ) (he : e+1 = d) : productPart B X Y d →ₗ[A] productPart B X Y e :=
  (extendL.comp ((KL ε).comp readL)).restrict (by
    intro x h
    change Admissible e (mapK ε x)
    rw [show e = d-1 by omega]
    exact mapK_ok ε h)

end
end GLCAmitsurWord
