import GLCAmitsurCanonicalTracks

/-! First composition constraint for chosen naturality homotopies.
The degree −2 witness is data. No higher coherence is built into the family. -/
open CategoryTheory
namespace GLCAmitsurNaturalityCell
open GLCAmitsurCohomologyRows GLCAmitsurCanonicalTracks
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {A : Type u} [CommRing A]
section
variable {X Y : Complex A} {f g : X ⟶ Y} {h k l : Homotopy f g}

/-- The degree −2 map whose signed differential is h − k. -/
structure Cell (h k : Homotopy f g) where
  hom : ∀ i j, X.X i ⟶ Y.X j
  zero : ∀ i j, j+2 ≠ i → hom i j = 0
  comm (q : ℕ) : h.hom (q+1) q - k.hom (q+1) q =
    hom (q+1) (q-1) ≫ Y.d (q-1) q - X.d (q+1) (q+2) ≫ hom (q+2) q

theorem cell_iff : Nonempty (Cell h k) ↔ Boundary h k := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom, e.zero, e.comm⟩
  · rintro ⟨r,z,e⟩
    exact ⟨⟨r,z,e⟩⟩

def stationary (h : Homotopy f g) : Cell h h where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm _ := by simp

def reverse (e : Cell h k) : Cell k h where
  hom i j := -e.hom i j
  zero i j z := by rw [e.zero _ _ z, neg_zero]
  comm q := by
    rw [← neg_sub, e.comm, Preadditive.neg_comp, Preadditive.comp_neg]
    abel

def joinCells (e : Cell h k) (d : Cell k l) : Cell h l where
  hom i j := e.hom i j + d.hom i j
  zero i j z := by rw [e.zero _ _ z, d.zero _ _ z, add_zero]
  comm q := by
    rw [← sub_add_sub_cancel _ (k.hom (q+1) q), e.comm, d.comm,
      Preadditive.add_comp, Preadditive.comp_add]
    abel

end

variable {J : Type v} [Category.{w} J] {D E : J ⥤ Complex A}
variable {app : ∀ i, D.obj i ⟶ E.obj i} {i j k : J}

/-- Chosen squares with a stationary unit. There is no assumption that
the objectwise maps form an ordinary natural transformation. -/
structure Squares (D E : J ⥤ Complex A) (app : ∀ i, D.obj i ⟶ E.obj i) where
  path : ∀ {i j} (a : i ⟶ j), Homotopy (D.map a ≫ app j) (app i ≫ E.map a)
  unit : ∀ i m n, (path (𝟙 i)).hom m n = 0

variable (s t : Squares D E app) (a : i ⟶ j) (b : j ⟶ k)

/-- Paste the two squares and identify their endpoints using the functor laws. -/
def paste : Homotopy (D.map (a ≫ b) ≫ app k) (app i ≫ E.map (a ≫ b)) :=
  (Homotopy.ofEq (by rw [D.map_comp, Category.assoc] :
      D.map (a ≫ b) ≫ app k = D.map a ≫ D.map b ≫ app k)).trans
    (((s.path b).compLeft (D.map a)).trans
      ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
        (((s.path a).compRight (E.map b)).trans
          (Homotopy.ofEq (by rw [E.map_comp, Category.assoc])))))

theorem paste_hom (m n : ℕ) :
    (paste s a b).hom m n =
      (D.map a).f m ≫ (s.path b).hom m n + (s.path a).hom m n ≫ (E.map b).f n := by
  simp only [paste, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, Pi.zero_apply, zero_add, add_zero]

/-- The first higher naturality equation, relative to all three chosen paths. -/
abbrev Triangle := Cell (paste s a b) (s.path (a ≫ b))

/-- Whisker and add two degree −2 changes. The middle differential terms
use the actual chain map equations on the two legs. -/
def pasteChange (x : Cell (s.path a) (t.path a)) (y : Cell (s.path b) (t.path b)) :
    Cell (paste s a b) (paste t a b) where
  hom m n := (D.map a).f m ≫ y.hom m n + x.hom m n ≫ (E.map b).f n
  zero m n z := by rw [x.zero _ _ z, y.zero _ _ z]; simp
  comm q := by
    rw [paste_hom, paste_hom, add_sub_add_comm, ← Preadditive.comp_sub,
      ← Preadditive.sub_comp, y.comm, x.comm]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
      Preadditive.comp_add, Category.assoc, (D.map a).comm_assoc, (E.map b).comm]
    abel

/-- Transport a chosen triangle even when its three boundary homotopies
have been independently modified by specified degree −2 witnesses. -/
def reface (x : Cell (s.path a) (t.path a)) (y : Cell (s.path b) (t.path b))
    (z : Cell (s.path (a ≫ b)) (t.path (a ≫ b))) (e : Triangle s a b) :
    Triangle t a b :=
  joinCells (reverse (pasteChange s t a b x y)) (joinCells e z)

theorem triangle_iff (x : Cell (s.path a) (t.path a)) (y : Cell (s.path b) (t.path b))
    (z : Cell (s.path (a ≫ b)) (t.path (a ≫ b))) :
    Nonempty (Triangle s a b) ↔ Nonempty (Triangle t a b) :=
  ⟨Nonempty.map (reface s t a b x y z),
    Nonempty.map (reface t s a b (reverse x) (reverse y) (reverse z))⟩

end
end GLCAmitsurNaturalityCell
