import GLCAmitsurBarTwo

/-! Degree-zero cycles identify with normalized choices of squares and triangles. -/
open CategoryTheory
namespace GLCAmitsurBarCycles
open GLCAmitsurCohomologyRows GLCAmitsurNaturalityCell GLCAmitsurNaturalityTriple
  GLCAmitsurBarTwo
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {A : Type u} [CommRing A] {J : Type v} [Category.{w} J]
variable (D E : J ⥤ Complex A)

/-- The two-skeleton data with degeneracies fixed, including unit triangles. -/
structure Family where
  app : ∀ i, D.obj i ⟶ E.obj i
  squares : Squares D E app
  binary : Binary squares
  left : ∀ {i j} (a : i ⟶ j), (binary.face (𝟙 i) a).hom = 0
  right : ∀ {i j} (a : i ⟶ j), (binary.face a (𝟙 j)).hom = 0

/-- The actual kernel in total degree zero. -/
abbrev Cycles := LinearMap.ker (delta D E 0)

variable {D E}

def diagonal {X Y : Complex A} (f : X ⟶ Y) : Entries X Y :=
  fun m n => if h : m = n then h ▸ f.f m else 0

theorem diagonal_apply {X Y : Complex A} (f : X ⟶ Y) (n : ℕ) :
    diagonal f n n = f.f n := by simp [diagonal]

def coordinates (x : Family D E) : Raw D E :=
  (fun i => diagonal (x.app i), fun _ _ a => (x.squares.path a).hom,
    fun _ _ _ a b => (x.binary.face a b).hom)

def pack (x : Family D E) : part D E 0 :=
  ⟨coordinates x, by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i m n e
      exact dif_neg (show m ≠ n by omega)
    · intro i j a m n e
      exact (x.squares.path a).zero m n (show n+1 ≠ m by omega)
    · intro i j k a b m n e
      exact (x.binary.face a b).zero m n (by omega)
    · intro i; funext m n; exact x.squares.unit i m n
    · intro i j a; exact x.left a
    · intro i j a; exact x.right a⟩

/-- A useful test for the whole kernel, with only the supported entries displayed. -/
theorem cycle_iff (x : part D E 0) :
    x ∈ Cycles D E ↔
      (∀ i m, x.val.1 i m m ≫ (E.obj i).d m (m+1) =
        (D.obj i).d m (m+1) ≫ x.val.1 i (m+1) (m+1)) ∧
      (∀ i j a q, (D.map a).f q ≫ x.val.1 j q q =
        (D.obj i).d q (q+1) ≫ x.val.2.1 i j a (q+1) q +
        x.val.2.1 i j a q (q-1) ≫ (E.obj j).d (q-1) q +
        x.val.1 i q q ≫ (E.map a).f q) ∧
      (∀ i j k a b q,
        (D.map a).f (q+1) ≫ x.val.2.1 j k b (q+1) q +
        x.val.2.1 i j a (q+1) q ≫ (E.map b).f q -
        x.val.2.1 i k (a ≫ b) (q+1) q =
        x.val.2.2 i j k a b (q+1) (q-1) ≫ (E.obj k).d (q-1) q -
        (D.obj i).d (q+1) (q+2) ≫ x.val.2.2 i j k a b (q+2) q) := by
  let y := delta D E 0 x
  have obj (i : J) (m : ℕ) : y.val.1 i m (m+1) = 0 ↔
      x.val.1 i m m ≫ (E.obj i).d m (m+1) =
        (D.obj i).d m (m+1) ≫ x.val.1 i (m+1) (m+1) := by
    have hh := (sub_eq_zero (a := x.val.1 i m m ≫ (E.obj i).d m (m+1))
      (b := (D.obj i).d m (m+1) ≫ x.val.1 i (m+1) (m+1)))
    nth_rw 1 [sub_eq_add_neg] at hh
    exact hh
  have arr (i j : J) (a : i ⟶ j) (q : ℕ) : y.val.2.1 i j a q q = 0 ↔
      (D.map a).f q ≫ x.val.1 j q q =
        (D.obj i).d q (q+1) ≫ x.val.2.1 i j a (q+1) q +
        x.val.2.1 i j a q (q-1) ≫ (E.obj j).d (q-1) q +
        x.val.1 i q q ≫ (E.map a).f q := by
    rw [← sub_eq_iff_eq_add, add_comm ((D.obj i).d q (q+1) ≫ _)]
    exact sub_eq_zero (a := (D.map a).f q ≫ x.val.1 j q q - x.val.1 i q q ≫ (E.map a).f q)
      (b := x.val.2.1 i j a q (q-1) ≫ (E.obj j).d (q-1) q +
        (D.obj i).d q (q+1) ≫ x.val.2.1 i j a (q+1) q)
  have pair (i j k : J) (a : i ⟶ j) (b : j ⟶ k) (q : ℕ) :
      y.val.2.2 i j k a b (q+1) q = 0 ↔
        (D.map a).f (q+1) ≫ x.val.2.1 j k b (q+1) q +
        x.val.2.1 i j a (q+1) q ≫ (E.map b).f q -
        x.val.2.1 i k (a ≫ b) (q+1) q =
        x.val.2.2 i j k a b (q+1) (q-1) ≫ (E.obj k).d (q-1) q -
        (D.obj i).d (q+1) (q+2) ≫ x.val.2.2 i j k a b (q+2) q := by
    rw [add_sub_right_comm, eq_comm (a := _ + _)]
    have hh := sub_eq_zero
      (a := x.val.2.2 i j k a b (q+1) (q-1) ≫ (E.obj k).d (q-1) q -
        (D.obj i).d (q+1) (q+2) ≫ x.val.2.2 i j k a b (q+2) q)
      (b := (D.map a).f (q+1) ≫ x.val.2.1 j k b (q+1) q -
        x.val.2.1 i k (a ≫ b) (q+1) q + x.val.2.1 i j a (q+1) q ≫ (E.map b).f q)
    nth_rw 1 [sub_eq_add_neg (x.val.2.2 i j k a b (q+1) (q-1) ≫ (E.obj k).d (q-1) q) _] at hh
    exact hh
  change y = 0 ↔ _
  constructor
  · intro h
    exact ⟨fun i m => (obj i m).mp (by rw [h]; rfl),
      fun i j a q => (arr i j a q).mp (by rw [h]; rfl),
      fun i j k a b q => (pair i j k a b q).mp (by rw [h]; rfl)⟩
  · rintro ⟨p,h,r⟩
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i m n
      by_cases e : n = m+1
      · subst n; exact (obj i m).mpr (p _ _)
      · exact y.property.1 i m n (by omega)
    · funext i j a m n
      by_cases e : m = n
      · subst m; exact (arr i j a n).mpr (h _ _ _ _)
      · exact y.property.2.1 i j a m n (by omega)
    · funext i j k a b m n
      by_cases e : m = n+1
      · subst m; exact (pair i j k a b n).mpr (r _ _ _ _ _ _)
      · exact y.property.2.2.1 i j k a b m n (by omega)

def encode (x : Family D E) : Cycles D E :=
  ⟨pack x, (cycle_iff _).mpr (by
    refine ⟨?_,?_,?_⟩
    · intro i m
      dsimp only [pack, coordinates]
      rw [diagonal_apply, diagonal_apply]
      exact (x.app i).comm _ _
    · intro i j a q
      have e := (x.squares.path a).comm q
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel q (q+1) from rfl), prevD_nat] at e
      dsimp only [pack, coordinates]
      rw [diagonal_apply, diagonal_apply]
      exact e
    · intro i j k a b q
      have e := (x.binary.face a b).comm q
      rw [paste_hom] at e
      exact e)⟩

variable (z : Cycles D E)

def apps (i : J) : D.obj i ⟶ E.obj i where
  f q := z.val.val.1 i q q
  comm' q m h := by
    have e : q+1=m := h
    subst m
    exact ((cycle_iff _).mp z.property).1 i q

def paths : Squares D E (apps z) where
  path := fun {i j} a => {
    hom := z.val.val.2.1 i j a
    zero := fun m n h => z.val.property.2.1 i j a m n (by
      change n+1 ≠ m at h
      omega)
    comm := fun q => by
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel q (q+1) from rfl), prevD_nat]
      exact ((cycle_iff _).mp z.property).2.1 i j a q }
  unit i m n := congrFun (congrFun (z.val.property.2.2.2.1 i) m) n

def witnesses : Binary (paths z) where
  face := fun {i j k} a b => {
    hom := z.val.val.2.2 i j k a b
    zero := fun m n h => z.val.property.2.2.1 i j k a b m n (by omega)
    comm := fun q => by
      rw [paste_hom]
      exact ((cycle_iff _).mp z.property).2.2 i j k a b q }

def decode : Family D E where
  app := apps z
  squares := paths z
  binary := witnesses z
  left := fun {_ _} a => z.val.property.2.2.2.2.1 _ _ a
  right := fun {_ _} a => z.val.property.2.2.2.2.2 _ _ a

theorem encode_decode : encode (decode z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i m n
  change diagonal (apps z i) m n = z.val.val.1 i m n
  by_cases e : m = n
  · subst n; rw [diagonal_apply]; rfl
  · rw [diagonal, dif_neg e, z.val.property.1 i m n (by omega)]

theorem ext {x y : Family D E} (h : x.app = y.app)
    (p : ∀ i j (a : i ⟶ j), (x.squares.path a).hom = (y.squares.path a).hom)
    (b : ∀ i j k (a : i ⟶ j) (c : j ⟶ k),
      (x.binary.face a c).hom = (y.binary.face a c).hom) : x = y := by
  rcases x with ⟨f,s,r,_,_⟩
  rcases y with ⟨g,t,u,_,_⟩
  change f = g at h
  subst g
  have hp : s = t := by
    cases s; cases t; congr 1; funext i j a; exact Homotopy.ext (p i j a)
  subst t
  have hb : r = u := by
    cases r; cases u; congr 1; funext i j k a c
    have eq := b i j k a c
    exact (show ∀ {h k : Homotopy _ _} (r t : Cell h k), r.hom = t.hom → r = t from by
      rintro h k ⟨x,_,_⟩ ⟨y,_,_⟩ he
      change x=y at he
      subst y
      rfl) _ _ eq
  subst u
  rfl

theorem decode_encode (x : Family D E) : decode (encode x) = x := by
  apply ext
  · funext i
    apply HomologicalComplex.hom_ext
    intro q
    exact diagonal_apply (x.app i) q
  · intros; rfl
  · intros; rfl

def cycleEquiv : Family D E ≃ Cycles D E where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

end
end GLCAmitsurBarCycles
