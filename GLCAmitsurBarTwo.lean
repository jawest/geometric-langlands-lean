import GLCAmitsurNaturalityTriple

/-! The first three columns of the normalized bar mapping complex.
Object, arrow and composable-pair coordinates are retained in every total degree.
The pair coordinate has the opposite sign from the usual totalization convention. -/
open CategoryTheory
namespace GLCAmitsurBarTwo
open GLCAmitsurCohomologyRows GLCAmitsurNaturalityTriple
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
variable {A : Type u} [CommRing A]

section
variable {X Y Z : Complex A}

def pre (a : X ⟶ Y) : Entries Y Z →ₗ[A] Entries X Z where
  toFun x m n := a.f m ≫ x m n
  map_add' x y := by funext m n; exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' c x := by funext m n; exact Linear.comp_smul _ _ _ (a.f m) c (x m n)

def post (b : Y ⟶ Z) : Entries X Y →ₗ[A] Entries X Z where
  toFun x m n := x m n ≫ b.f n
  map_add' x y := by funext m n; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c x := by funext m n; exact Linear.smul_comp _ _ _ c (x m n) (b.f n)

/-- Odd internal degrees use the plus in the Hom differential. -/
def vertical (odd : Bool) : Entries X Y →ₗ[A] Entries X Y where
  toFun x m n := x m (n-1) ≫ Y.d (n-1) n +
    if odd then X.d m (m+1) ≫ x (m+1) n else -(X.d m (m+1) ≫ x (m+1) n)
  map_add' x y := by
    funext m n
    cases odd <;> simp [Preadditive.comp_add, Preadditive.add_comp] <;> abel
  map_smul' c x := by
    funext m n
    cases odd <;> simp [Linear.smul_comp, Linear.comp_smul, smul_add, smul_neg]

theorem vert_pre (o : Bool) (a : X ⟶ Y) (x : Entries Y Z) :
    vertical o (pre a x) = pre a (vertical o x) := by
  funext m n
  cases o <;> simp [vertical, pre, Preadditive.comp_add, Category.assoc]

theorem vert_post (o : Bool) (b : Y ⟶ Z) (x : Entries X Y) :
    vertical o (post b x) = post b (vertical o x) := by
  funext m n
  cases o <;> simp [vertical, post, Preadditive.add_comp, Category.assoc]

theorem vert_sq (o : Bool) (x : Entries X Y) :
    vertical (!o) (vertical o x) = 0 := by
  funext m n
  have hz : Y.d 0 0 = 0 := Y.shape _ _ (by decide)
  cases o <;> cases n <;>
    simp [vertical, hz, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

def Supported (d : ℤ) (x : Entries X Y) : Prop :=
  ∀ m n : ℕ, (m : ℤ) + d ≠ n → x m n = 0

theorem vert_support {d : ℤ} {x : Entries X Y} (o : Bool) (hx : Supported d x) :
    Supported (d+1) (vertical o x) := by
  intro m n e
  have hz : x (m+1) n = 0 := hx _ _ (by omega)
  have ht : x m (n-1) ≫ Y.d (n-1) n = 0 := by
    cases n with
    | zero => rw [show Y.d (0-1) 0 = 0 from Y.shape _ _ (by decide), Limits.comp_zero]
    | succ n => rw [hx _ _ (by omega), Limits.zero_comp]
  simp [vertical, hz, ht]

end

variable {J : Type v} [Category.{w} J] (D E : J ⥤ Complex A)

abbrev Objects := ∀ i, Entries (D.obj i) (E.obj i)
abbrev Arrows := ∀ i j : J, (i ⟶ j) → Entries (D.obj i) (E.obj j)
abbrev Pairs := ∀ i j k : J, (i ⟶ j) → (j ⟶ k) → Entries (D.obj i) (E.obj k)
abbrev Raw := Objects D E × Arrows D E × Pairs D E

def hZero (x : Objects D E) : Arrows D E :=
  fun i j a => pre (D.map a) (x j) - post (E.map a) (x i)

def hOne (y : Arrows D E) : Pairs D E :=
  fun i j k a b => pre (D.map a) (y j k b) - y i k (a ≫ b) + post (E.map b) (y i j a)

theorem horizontal_sq (x : Objects D E) : hOne D E (hZero D E x) = 0 := by
  funext i j k a b m n
  simp [hOne, hZero, pre, post, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]

/-- The signs give d f, ∂ f − d h, d r − ∂ h on (f,h,r). -/
def total (o : Bool) : Raw D E →ₗ[A] Raw D E where
  toFun u := (fun i => vertical o (u.1 i),
    (fun i j a => hZero D E u.1 i j a - vertical (!o) (u.2.1 i j a)),
    (fun i j k a b => vertical o (u.2.2 i j k a b) - hOne D E u.2.1 i j k a b))
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; simp
    · funext i j a; simp [hZero]; abel
    · funext i j k a b; simp [hOne]; abel
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; simp
    · funext i j a; simp [hZero, smul_sub]
    · funext i j k a b; simp [hOne, smul_sub, smul_add]

theorem total_sq (o : Bool) (u : Raw D E) : total D E (!o) (total D E o u) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; exact vert_sq o _
  · funext i j a
    have sq := vert_sq (!o) (u.2.1 i j a)
    simp only [Bool.not_not] at sq
    simp [total, hZero, vert_pre, vert_post, sq]
  · funext i j k a b
    have h := congrFun (congrFun (congrFun (congrFun (congrFun
      (horizontal_sq D E u.1) i) j) k) a) b
    simp only [hOne, Pi.zero_apply] at h
    simp only [total, LinearMap.coe_mk, AddHom.coe_mk, hOne, map_sub, map_add, vert_sq,
      vert_pre, vert_post, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    refine Eq.trans ?_ (show - (pre (D.map a) (hZero D E u.1 j k b) - hZero D E u.1 i k (a ≫ b) + post (E.map b) (hZero D E u.1 i j a)) = 0 by rw [h, neg_zero])
    abel

/-- Normalized coordinates of total degree d. -/
def part (d : ℤ) : Submodule A (Raw D E) where
  carrier := {u |
    (∀ i, Supported d (u.1 i)) ∧
    (∀ i j a, Supported (d-1) (u.2.1 i j a)) ∧
    (∀ i j k a b, Supported (d-2) (u.2.2 i j k a b)) ∧
    (∀ i, u.2.1 i i (𝟙 i) = 0) ∧
    (∀ i j a, u.2.2 i i j (𝟙 i) a = 0) ∧
    (∀ i j a, u.2.2 i j j a (𝟙 j) = 0)}
  zero_mem' := by simp [Supported]
  add_mem' := by
    rintro u v ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ ⟨k₀,k₁,k₂,k₃,k₄,k₅⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i m n e; simp [h₀ i m n e, k₀ i m n e]
    · intro i j a m n e; simp [h₁ i j a m n e, k₁ i j a m n e]
    · intro i j k a b m n e; simp [h₂ i j k a b m n e, k₂ i j k a b m n e]
    · intro i; simp [h₃, k₃]
    · intro i j a; simp [h₄, k₄]
    · intro i j a; simp [h₅, k₅]
  smul_mem' := by
    rintro c u ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i m n e; simp [h₀ i m n e]
    · intro i j a m n e; simp [h₁ i j a m n e]
    · intro i j k a b m n e; simp [h₂ i j k a b m n e]
    · intro i; simp [h₃]
    · intro i j a; simp [h₄]
    · intro i j a; simp [h₅]

theorem total_mem (d : ℤ) (o : Bool) (u : Raw D E) (h : u ∈ part D E d) :
    total D E o u ∈ part D E (d+1) := by
  obtain ⟨p,q,r,z,l,t⟩ := h
  refine ⟨fun i => vert_support o (p i),?_,?_,?_,?_,?_⟩
  · intro i j a m n e
    have h₁ := vert_support (!o) (q i j a) m n (by omega)
    simp [total, hZero, pre, post, p i m n (by omega), p j m n (by omega), h₁]
  · intro i j k a b m n e
    have h₂ := vert_support o (r i j k a b) m n (by omega)
    simp [total, hOne, pre, post, q i j a m n (by omega), q j k b m n (by omega),
      q i k (a ≫ b) m n (by omega), h₂]
  · intro i
    funext m n
    simp [total, hZero, pre, post, z]
  · intro i j a
    funext m n
    simp [total, hOne, pre, post, z, l]
  · intro i j a
    funext m n
    simp [total, hOne, pre, post, z, t]

def delta (d : ℤ) : part D E d →ₗ[A] part D E (d+1) :=
  (total D E (decide (d % 2 = 1))).restrict (total_mem D E d _)

theorem delta_sq (d : ℤ) (u : part D E d) :
    delta D E (d+1) (delta D E d u) = 0 := by
  apply Subtype.ext
  change total D E (decide ((d+1)%2 = 1)) (total D E (decide (d%2 = 1)) u.val) = 0
  have parity : decide ((d+1)%2 = 1) = !decide (d%2 = 1) := by
    by_cases h : d % 2 = 1
    · simp [h, show (d+1)%2 ≠ 1 by omega]
    · simp [h, show (d+1)%2 = 1 by omega]
  rw [parity, total_sq]

def bar : CochainComplex (ModuleCat.{max u v w} A) ℤ :=
  CochainComplex.of (fun d => ModuleCat.of A (part D E d))
    (fun d => ModuleCat.ofHom (delta D E d)) (by
      intro d
      apply ModuleCat.hom_ext
      exact LinearMap.ext (delta_sq D E d))

theorem bar_d (d : ℤ) : (bar D E).d d (d+1) = ModuleCat.ofHom (delta D E d) :=
  CochainComplex.of_d _ _ _ _

end
end GLCAmitsurBarTwo
