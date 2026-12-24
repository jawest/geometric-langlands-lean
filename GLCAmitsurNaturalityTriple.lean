import GLCAmitsurNaturalityCell

/-! The ternary constraint for chosen squares with chosen binary witnesses.
The four terms are ordered by the omitted vertex of the indexing 3-simplex. -/
open CategoryTheory
namespace GLCAmitsurNaturalityTriple
open GLCAmitsurCohomologyRows GLCAmitsurNaturalityCell
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
variable {A : Type u} [CommRing A]

abbrev Entries (X Y : Complex A) := ∀ i j, X.X i ⟶ Y.X j

section
variable {X Y : Complex A}

/-- In odd degree −3 the Hom differential has a plus between the terms. -/
def dThree (r : Entries X Y) : Entries X Y := fun m n =>
  r m (n-1) ≫ Y.d (n-1) n + X.d m (m+1) ≫ r (m+1) n

/-- A chosen degree −3 primitive of the specified degree −2 entries. -/
structure Primitive (f : Entries X Y) where
  hom : Entries X Y
  zero : ∀ i j, j+3 ≠ i → hom i j = 0
  comm : ∀ q, f (q+2) q = dThree hom (q+2) q

/-- The odd sign makes the two mixed terms cancel. At the bottom degree
we must use the missing predecessor differential separately. -/
theorem dThree_closed (r : Entries X Y) (q : ℕ) :
    dThree r (q+1) (q-1) ≫ Y.d (q-1) q -
      X.d (q+1) (q+2) ≫ dThree r (q+2) q = 0 := by
  cases q with
  | zero =>
    have d : Y.d 0 0 = 0 := Y.shape _ _ (by decide)
    simp [dThree, d]
  | succ q =>
    simp [dThree, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

end

variable {J : Type v} [Category.{w} J] {D E : J ⥤ Complex A}
variable {app : ∀ i, D.obj i ⟶ E.obj i} {i j k l : J}
variable {s t : Squares D E app}

/-- Actual choices of the binary homotopies, with a shared naturality path
for every arrow. No ternary constraint is assumed. -/
structure Binary (s : Squares D E app) where
  face : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), Triangle s a b

variable (r : Binary s) (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l)

/-- Right reduction minus left reduction. The exterior faces require
precomposition and postcomposition by the indicated structure maps. -/
def defect : Entries (D.obj i) (E.obj l) := fun m n =>
  (D.map a).f m ≫ (r.face b c).hom m n - (r.face (a ≫ b) c).hom m n +
    (r.face a (b ≫ c)).hom m n - (r.face a b).hom m n ≫ (E.map c).f n

/-- The defect is closed even without a chosen ternary witness. -/
theorem closed (q : ℕ) :
    defect r a b c (q+1) (q-1) ≫ (E.obj l).d (q-1) q -
      (D.obj i).d (q+1) (q+2) ≫ defect r a b c (q+2) q = 0 := by
  have assoc := congrArg (fun z : i ⟶ l => (s.path z).hom (q+1) q) (Category.assoc a b c)
  calc
    _ = (D.map a).f (q+1) ≫
          ((paste s b c).hom (q+1) q - (s.path (b ≫ c)).hom (q+1) q) -
        ((paste s (a ≫ b) c).hom (q+1) q - (s.path ((a ≫ b) ≫ c)).hom (q+1) q) +
        ((paste s a (b ≫ c)).hom (q+1) q - (s.path (a ≫ b ≫ c)).hom (q+1) q) -
        ((paste s a b).hom (q+1) q - (s.path (a ≫ b)).hom (q+1) q) ≫ (E.map c).f q := by
      rw [(r.face b c).comm, (r.face (a ≫ b) c).comm, (r.face a (b ≫ c)).comm,
        (r.face a b).comm]
      simp only [defect, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
        Preadditive.comp_add, Category.assoc, (D.map a).comm_assoc, (E.map c).comm]
      abel
    _ = 0 := by
      dsimp only at assoc
      rw [assoc]
      simp only [paste_hom, Functor.map_comp, HomologicalComplex.comp_f, Preadditive.sub_comp,
        Preadditive.comp_sub, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      abel

/-- The obstruction as an actual degree −2 self-cell on the long path. -/
def loopCell : Cell (s.path (a ≫ b ≫ c)) (s.path (a ≫ b ≫ c)) where
  hom := defect r a b c
  zero m n e := by
    simp only [defect, (r.face b c).zero _ _ e, (r.face (a ≫ b) c).zero _ _ e,
      (r.face a (b ≫ c)).zero _ _ e, (r.face a b).zero _ _ e]
    simp
  comm q := by rw [sub_self, closed]

/-- The actual ternary datum, relative to all four prescribed faces. -/
abbrev Tetrahedron := Primitive (defect r a b c)

/-- Replacing paths along individual arrows, once for each arrow. -/
def rebase (z : ∀ {u v : J} (f : u ⟶ v), Cell (s.path f) (t.path f)) : Binary t where
  face a b := reface s t a b (z a) (z b) (z (a ≫ b)) (r.face a b)

/-- The same change must be used on shared arrows. With that agreement
the four changes cancel strictly, including the two long-edge expressions. -/
theorem rebase_defect (z : ∀ {u v : J} (f : u ⟶ v), Cell (s.path f) (t.path f)) :
    defect (rebase r z) a b c = defect r a b c := by
  funext m n
  have assoc := congrArg (fun f : i ⟶ l => (z f).hom m n) (Category.assoc a b c)
  simp only [defect, rebase, reface, joinCells, reverse, pasteChange, assoc, Functor.map_comp,
    HomologicalComplex.comp_f, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]
  abel

/-- A change of the binary witnesses, with the naturality paths fixed.
The four faces used below may have different primitives. -/
structure Change (p r : Binary s) where
  witness : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k),
    Primitive (fun m n => (p.face a b).hom m n - (r.face a b).hom m n)

variable {p : Binary s}

/-- Alternating sum of the four changes, with the same exterior whiskering
as in the obstruction. -/
def changeDefect (z : Change p r) :
    Primitive (fun m n => defect p a b c m n - defect r a b c m n) where
  hom m n := (D.map a).f m ≫ (z.witness b c).hom m n -
    (z.witness (a ≫ b) c).hom m n + (z.witness a (b ≫ c)).hom m n -
    (z.witness a b).hom m n ≫ (E.map c).f n
  zero m n e := by
    rw [(z.witness b c).zero _ _ e, (z.witness (a ≫ b) c).zero _ _ e,
      (z.witness a (b ≫ c)).zero _ _ e, (z.witness a b).zero _ _ e]
    simp
  comm q := by
    dsimp only [defect]
    rw [sub_sub_sub_comm, add_sub_add_comm, sub_sub_sub_comm,
      ← Preadditive.comp_sub, ← Preadditive.sub_comp]
    have w₀ := (z.witness b c).comm q
    have w₁ := (z.witness (a ≫ b) c).comm q
    have w₂ := (z.witness a (b ≫ c)).comm q
    have w₃ := (z.witness a b).comm q
    rw [w₀, w₁, w₂, w₃]
    simp only [dThree, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
      Preadditive.comp_add, Category.assoc, (D.map a).comm_assoc, (E.map c).comm]
    abel

/-- Modify a chosen ternary witness by the explicit degree −3 correction. -/
def transport (z : Change p r) (e : Tetrahedron r a b c) : Tetrahedron p a b c where
  hom m n := (changeDefect r a b c z).hom m n + e.hom m n
  zero m n h := by rw [(changeDefect r a b c z).zero _ _ h, e.zero _ _ h, add_zero]
  comm q := by
    have h := (changeDefect r a b c z).comm q
    rw [← sub_add_cancel (defect p a b c (q+2) q) (defect r a b c (q+2) q), h, e.comm]
    simp only [dThree, Preadditive.add_comp, Preadditive.comp_add]
    abel

def reverseChange (z : Change p r) : Change r p where
  witness a b := {
    hom := fun m n => -(z.witness a b).hom m n
    zero := fun m n h => by rw [(z.witness a b).zero _ _ h, neg_zero]
    comm := fun q => by
      have h := (z.witness a b).comm q
      rw [← neg_sub, h]
      simp only [dThree, Preadditive.neg_comp, Preadditive.comp_neg, neg_add] }

theorem transport_iff (z : Change p r) :
    Nonempty (Tetrahedron p a b c) ↔ Nonempty (Tetrahedron r a b c) :=
  ⟨Nonempty.map (transport p a b c (reverseChange r z)), Nonempty.map (transport r a b c z)⟩

/-- Independent degree −3 perturbations indexed by composable pairs. -/
structure Adjustment (D E : J ⥤ Complex A) where
  hom : ∀ {i j k} (_a : i ⟶ j) (_b : j ⟶ k), Entries (D.obj i) (E.obj k)
  zero : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k) m n, n+3 ≠ m → hom a b m n = 0

/-- Add the differential of each perturbation. Closedness proves that the
result still fills the same naturality paths on each pair. -/
def adjust (z : Adjustment D E) : Binary s where
  face a b := {
    hom := fun m n => dThree (z.hom a b) m n + (r.face a b).hom m n
    zero := by
      intro m n h
      rw [(r.face a b).zero _ _ h, add_zero, dThree, z.zero a b (m+1) n (by omega),
        Limits.comp_zero, add_zero]
      cases n with
      | zero =>
        rw [show (E.obj _).d (0-1) 0 = 0 from HomologicalComplex.shape _ _ _ (by decide),
          Limits.comp_zero]
      | succ n => rw [z.zero a b m _ (by omega), Limits.zero_comp]
    comm := by
      intro q
      rw [(r.face a b).comm, Preadditive.add_comp, Preadditive.comp_add,
        add_sub_add_comm, dThree_closed, zero_add] }

def adjustedChange (z : Adjustment D E) : Change (adjust r z) r where
  witness a b := {
    hom := z.hom a b
    zero := z.zero a b
    comm := fun _ => add_sub_cancel_right _ _ }

/-- Apply the corrected ternary witness without asking for any new fillers. -/
def adjustTetrahedron (z : Adjustment D E) (e : Tetrahedron r a b c) :
    Tetrahedron (adjust r z) a b c :=
  transport r a b c (adjustedChange r z) e

end
end GLCAmitsurNaturalityTriple
