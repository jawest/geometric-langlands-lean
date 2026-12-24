import GLCAmitsurBarClass

/-! The semilinear subcomplex of the normalized two-skeleton. -/
open CategoryTheory TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarScalar
open GLCAmitsurCohomologyRows GLCAmitsurNaturalityTriple GLCAmitsurBarTwo
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
  GLCAmitsurCanonicalCosimplicial
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k : SimplexCategory}

abbrev changeOf (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (a : i ⟶ j) :
    power A B (i.len+1) →ₐ[A] power A B (j.len+1) :=
  mapSlots A B _ _ a.toOrderHom

theorem change_id (x : power A B (i.len+1)) : changeOf A B (𝟙 i) x = x :=
  DFunLike.congr_fun (mapSlots_id A B (i.len+1)) x

theorem change_comp (a : i ⟶ j) (b : j ⟶ k) (x : power A B (i.len+1)) :
    changeOf A B (a ≫ b) x = changeOf A B b (changeOf A B a x) :=
  DFunLike.congr_fun (mapSlots_comp A B _ _ _ a.toOrderHom b.toOrderHom).symm x

/-- Stage actions on the actual complexes, compatible with every simplex operator. -/
structure Actions (B : Type u) [CommRing B] [Algebra A B] (D : SimplexCategory ⥤ Complex A) where
  act : ∀ i, power A B (i.len+1) →ₐ[A] End (D.obj i)
  natural : ∀ {i j} (a : i ⟶ j) (x : power A B (i.len+1)),
    act i x ≫ D.map a = D.map a ≫ act j (changeOf A B a x)

/-- Actual tensor powers, including degeneracies and maps with repeated slots. -/
def tensorActions (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) :
    Actions B ((cosimplicialFunctor (B := B)).obj X) where
  act i := action X i.len
  natural := by
    intro i j a r
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    change (changeOf A B a (r*b)) ⊗ₜ[A] x =
      (changeOf A B a r * changeOf A B a b) ⊗ₜ[A] x
    rw [map_mul]

variable {D E : SimplexCategory ⥤ Complex A} (R : Actions B D) (S : Actions B E)

/-- Equivariance of all entries, with scalars pushed along the operator. -/
def along (a : i ⟶ j) : Submodule A (Entries (D.obj i) (E.obj j)) where
  carrier := {f | ∀ x, pre (R.act i x) f = post (S.act j (changeOf A B a x)) f}
  zero_mem' := by intro x; rw [map_zero, map_zero]
  add_mem' := by intro f g h k x; rw [map_add, map_add, h x, k x]
  smul_mem' := by intro c f h x; rw [map_smul, map_smul, h x]

theorem along_iff (a : i ⟶ j) (f : Entries (D.obj i) (E.obj j)) :
    f ∈ along R S a ↔ ∀ x m n, (R.act i x).f m ≫ f m n =
      f m n ≫ (S.act j (changeOf A B a x)).f n := by
  constructor
  · intro h x m n
    exact congrFun (congrFun (h x) m) n
  · intro h x
    funext m n
    exact h x m n

theorem along_vertical (o : Bool) (a : i ⟶ j) {f : Entries (D.obj i) (E.obj j)}
    (h : f ∈ along R S a) : vertical o f ∈ along R S a := by
  intro x
  rw [← vert_pre, ← vert_post, h x]

theorem along_pre (a : i ⟶ j) (b : j ⟶ k) {f : Entries (D.obj j) (E.obj k)}
    (h : f ∈ along R S b) : pre (D.map a) f ∈ along R S (a ≫ b) := by
  rw [along_iff] at h ⊢
  intro x m n
  change (R.act i x).f m ≫ (D.map a).f m ≫ f m n =
    ((D.map a).f m ≫ f m n) ≫ (S.act k (changeOf A B (a ≫ b) x)).f n
  have e := congrArg (fun g => g.f m) (R.natural a x)
  simp only [HomologicalComplex.comp_f] at e
  rw [← Category.assoc, e, Category.assoc, h, change_comp, Category.assoc]

theorem along_post (a : i ⟶ j) (b : j ⟶ k) {f : Entries (D.obj i) (E.obj j)}
    (h : f ∈ along R S a) : post (E.map b) f ∈ along R S (a ≫ b) := by
  rw [along_iff] at h ⊢
  intro x m n
  change (R.act i x).f m ≫ f m n ≫ (E.map b).f n =
    (f m n ≫ (E.map b).f n) ≫ (S.act k (changeOf A B (a ≫ b) x)).f n
  have e := congrArg (fun g => g.f n) (S.natural b (changeOf A B a x))
  simp only [HomologicalComplex.comp_f] at e
  rw [← Category.assoc, h, Category.assoc, e, change_comp, Category.assoc]

/-- Object entries are linear at their own stage. Arrow and pair entries
are semilinear along the arrow and its indicated composite, respectively. -/
def compatible : Submodule A (Raw D E) where
  carrier := {u | (∀ i, u.1 i ∈ along R S (𝟙 i)) ∧
    (∀ i j a, u.2.1 i j a ∈ along R S a) ∧
    (∀ i j k a b, u.2.2 i j k a b ∈ along R S (a ≫ b))}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ _ _ => Submodule.zero_mem _,
    fun _ _ _ _ _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨x,y,z⟩ ⟨x',y',z'⟩
    exact ⟨fun i => Submodule.add_mem _ (x i) (x' i),
      fun i j a => Submodule.add_mem _ (y i j a) (y' i j a),
      fun i j k a b => Submodule.add_mem _ (z i j k a b) (z' i j k a b)⟩
  smul_mem' := by
    rintro c f ⟨x,y,z⟩
    exact ⟨fun i => Submodule.smul_mem _ c (x i),
      fun i j a => Submodule.smul_mem _ c (y i j a),
      fun i j k a b => Submodule.smul_mem _ c (z i j k a b)⟩

theorem preserved (o : Bool) {u : Raw D E} (h : u ∈ compatible R S) :
    total D E o u ∈ compatible R S := by
  obtain ⟨x,y,z⟩ := h
  refine ⟨fun i => along_vertical R S o _ (x i), ?_, ?_⟩
  · intro i j a
    have l := along_pre R S a (𝟙 j) (x j)
    have r := along_post R S (𝟙 i) a (x i)
    rw [Category.comp_id] at l
    rw [Category.id_comp] at r
    exact (along R S a).sub_mem ((along R S a).sub_mem l r) (along_vertical R S _ _ (y i j a))
  · intro i j k a b
    let V := along R S (a ≫ b)
    exact V.sub_mem (along_vertical R S _ _ (z i j k a b))
      (V.add_mem (V.sub_mem (along_pre R S a b (y j k b)) (y i k (a ≫ b)))
        (along_post R S a b (y i j a)))

def layer (n : ℤ) := (compatible R S).comap (part D E n).subtype

def differential (n : ℤ) : layer R S n →ₗ[A] layer R S (n+1) :=
  (delta D E n).restrict (fun _ h => preserved R S (decide (n%2=1)) h)

def scalarBar : CochainComplex (ModuleCat.{u} A) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of A (layer R S n))
    (fun n => ModuleCat.ofHom (differential R S n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro u
      exact Subtype.ext (delta_sq D E n u.val))

theorem scalarBar_d (n : ℤ) : (scalarBar R S).d n (n+1) =
    ModuleCat.ofHom (differential R S n) :=
  CochainComplex.of_d _ _ _ _

/-- Forgetting stage linearity is a genuine chain map in all total degrees. -/
def inclusion : scalarBar R S ⟶ bar D E where
  f n := ModuleCat.ofHom (layer R S n).subtype
  comm' n m h := by
    have e : n + 1 = m := h
    subst m
    rw [bar_d, scalarBar_d]
    rfl

end
end GLCAmitsurBarScalar
