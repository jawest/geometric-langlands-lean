import GLCAmitsurTotalOverlapHomotopy

/-! The ordinary universal property of the signed finite-diagonal total:
chain maps into it are precisely families of coordinate maps satisfying
the signed recurrence. This is not a derived-limit identification. -/
open CategoryTheory
open scoped BigOperators
namespace GLCAmitsurTotalCone
open GLCFirstQuadrantCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
variable (L : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "T" => K.total up

/-- The projectors jointly detect arbitrary maps into a total degree. -/
theorem project_ext (n : ℕ) {M : ModuleCat.{u} A} (f g : M ⟶ (T).X n)
    (h : ∀ p q (e : p+q=n), f ≫ project K p q n e = g ≫ project K p q n e) : f = g := by
  calc
    f = f ≫ (∑ i : Fin (n+1), coordinate K n i ≫ summandIn K n i) := by
      rw [sum_coordinates, Category.comp_id]
    _ = g ≫ (∑ i : Fin (n+1), coordinate K n i ≫ summandIn K n i) := by
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (fun z => z ≫ summandIn K n i)
        (h i.val (n-i.val) (coord_degree n i))
    _ = g := by rw [sum_coordinates, Category.comp_id]

/-- The vertex coordinate has only the vertical differential. -/
theorem differential_to_vertex (n : ℕ) :
    (T).d n (n+1) ≫ project K 0 (n+1) (n+1) (Nat.zero_add _) =
      project K 0 n n (Nat.zero_add _) ≫ (K.X 0).d n (n+1) := (edge K).comm n (n+1) |>.symm

/-- All required source-to-column identities, including the bottom
and vertex boundary cases separately. -/
structure CoordinateCone where
  component (p q n : ℕ) : p+q=n → (L.X n ⟶ (K.X p).X q)
  vertex (n : ℕ) :
    L.d n (n+1) ≫ component 0 (n+1) (n+1) (Nat.zero_add _) =
      component 0 n n (Nat.zero_add _) ≫ (K.X 0).d n (n+1)
  bottom (n : ℕ) :
    L.d n (n+1) ≫ component (n+1) 0 (n+1) (Nat.add_zero _) =
      component n 0 n (Nat.add_zero _) ≫ (K.d n (n+1)).f 0
  interior (p q n : ℕ) (en : p+q+1=n) :
    L.d n (n+1) ≫ component (p+1) (q+1) (n+1) (by omega) =
      component p (q+1) n (by omega) ≫ (K.d p (p+1)).f (q+1) +
        ((-1 : ℤˣ)^(p+1)) • (component (p+1) q n (by omega) ≫ (K.X (p+1)).d q (q+1))

/-- Read the coordinates of an actual chain map. -/
def read (f : L ⟶ T) : CoordinateCone K L where
  component p q n e := f.f n ≫ project K p q n e
  vertex n := by rw [← Category.assoc, ← f.comm, Category.assoc, differential_to_vertex, Category.assoc]
  bottom n := by rw [← Category.assoc, ← f.comm, Category.assoc, differential_to_bottom, Category.assoc]
  interior p q n en := by
    rw [← Category.assoc, ← f.comm, Category.assoc, differential_to_interior K p q n en,
      Preadditive.comp_add, Linear.comp_units_smul, Category.assoc, Category.assoc]

/-- Synthesize one degree from its finite diagonal family. -/
def assembleAt (s : CoordinateCone K L) (n : ℕ) : L.X n ⟶ (T).X n :=
  ∑ i : Fin (n+1), s.component i.val (n-i.val) n (coord_degree n i) ≫ summandIn K n i

theorem assembleAt_read (s : CoordinateCone K L) (p q n : ℕ) (e : p+q=n) :
    assembleAt K L s n ≫ project K p q n e = s.component p q n e := by
  let i : Fin (n+1) := ⟨p, by omega⟩
  rw [assembleAt, Preadditive.sum_comp, Finset.sum_eq_single i]
  · have hq : q=n-p := by omega
    subst q
    simp only [summandIn, i, Category.assoc, ι_project, Category.comp_id]
  · intro j _ hji
    have hj : j.val≠p := fun h => hji (Fin.ext h)
    simp only [summandIn, Category.assoc, ι_project_other K _ _ _ _ _ _ _ hj, Limits.comp_zero]
  · simp

/-- The coordinate recurrence assembles a genuine chain map. -/
def assemble (s : CoordinateCone K L) : L ⟶ T where
  f := assembleAt K L s
  comm' n m h := by
    change n+1=m at h
    subst m
    apply project_ext K
    intro p q e
    rw [Category.assoc, Category.assoc, assembleAt_read]
    cases p with
    | zero =>
      have hq : q=n+1 := by omega
      subst q
      rw [differential_to_vertex, ← Category.assoc, assembleAt_read]
      exact (s.vertex n).symm
    | succ p =>
      cases q with
      | zero =>
        have hp : p=n := by omega
        subst p
        rw [differential_to_bottom, ← Category.assoc, assembleAt_read]
        exact (s.bottom n).symm
      | succ q =>
        have en : p+q+1=n := by omega
        rw [differential_to_interior K p q n en, Preadditive.comp_add, Linear.comp_units_smul,
          ← Category.assoc, ← Category.assoc, assembleAt_read, assembleAt_read]
        exact (s.interior p q n en).symm

theorem assemble_read (f : L ⟶ T) : assemble K L (read K L f) = f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply project_ext K
  intro p q e
  exact assembleAt_read K L (read K L f) p q n e

theorem cone_ext {s t : CoordinateCone K L} (h : s.component = t.component) : s = t := by
  cases s
  cases t
  cases h
  rfl

theorem read_assemble (s : CoordinateCone K L) : read K L (assemble K L s) = s := by
  apply cone_ext
  funext p q n e
  exact assembleAt_read K L s p q n e

def coneEquiv : (L ⟶ T) ≃ CoordinateCone K L where
  toFun := read K L
  invFun := assemble K L
  left_inv := assemble_read K L
  right_inv := read_assemble K L

end
end GLCAmitsurTotalCone
