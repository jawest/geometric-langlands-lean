import GLCStraightRelative
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}

abbrev step (D : ℕ ⥤ SSet.{u}) (i : ℕ) := D.map (homOfLE (Nat.le_succ i))
abbrev tower (D : ℕ ⥤ SSet.{u}) (Y : SSet.{u}) (i : ℕ) :
    maps (D.obj (i+1)) Y ⟶ maps (D.obj i) Y := Spaces.restrict (step D i) Y
abbrev families (D : ℕ ⥤ SSet.{u}) (Y : SSet.{u}) :=
  space (Z := fun i => maps (D.obj i) Y) (tower D Y)

def swap (X Y : SSet.{u}) : X ⊗ Y ⟶ Y ⊗ X where
  app _ x := (x.2,x.1)
  naturality _ _ _ := rfl

def read (a : P ⟶ maps X Y) : P ⊗ X ⟶ Y := swap P X ≫ MonoidalClosed.uncurry a
def write (a : P ⊗ X ⟶ Y) : P ⟶ maps X Y := MonoidalClosed.curry (swap X P ≫ a)

theorem read_write (a : P ⊗ X ⟶ Y) : read (write a) = a := by
  rw [read,write,MonoidalClosed.uncurry_curry]
  rfl

theorem write_read (a : P ⟶ maps X Y) : write (read a) = a :=
  MonoidalClosed.curry_uncurry a

theorem read_inj : Function.Injective (read (P := P) (X := X) (Y := Y)) :=
  Function.LeftInverse.injective write_read

theorem read_restrict (a : P ⟶ maps X Y) (g : Q ⟶ X) :
    read (a ≫ Spaces.restrict g Y) = P ◁ g ≫ read a := by
  rw [read,Spaces.restrict,MonoidalClosed.uncurry_pre_app,read]
  rfl

theorem read_pre (a : P ⟶ maps X Y) (g : Q ⟶ P) : read (g ≫ a) = g ▷ X ≫ read a := by
  rw [read,MonoidalClosed.uncurry_natural_left,read]
  rfl

theorem nat_steps {b : ∀ i, P ⊗ D.obj i ⟶ Y}
    (e : ∀ i, P ◁ step D i ≫ b (i+1) = b i) {i j : ℕ} (f : i ⟶ j) :
    P ◁ D.map f ≫ b j = b i := by
  have h := leOfHom f
  rw [show f = homOfLE h from Subsingleton.elim _ _]
  clear f
  induction j, h using Nat.le_induction with
  | base => rw [show homOfLE (le_refl i) = 𝟙 i from rfl,D.map_id,MonoidalCategory.whiskerLeft_id,Category.id_comp]
  | succ n hn ih =>
    rw [show homOfLE (Nat.le_succ_of_le hn) = homOfLE hn ≫ homOfLE (Nat.le_succ n) from
      Subsingleton.elim _ _,D.map_comp,MonoidalCategory.whiskerLeft_comp,Category.assoc,show P ◁ D.map (homOfLE (Nat.le_succ n)) ≫ b (n+1) = b n from e n,ih]

def asCocone (a : P ⟶ families D Y) (h : Strict a) : Cocone (D ⋙ tensorLeft P) where
  pt := Y
  ι := {
    app i := read (leg a i)
    naturality := by
      intro i j f
      change P ◁ D.map f ≫ read (leg a j) = read (leg a i)
      apply nat_steps (b := fun i => read (leg a i)) _ f
      intro m
      exact (read_restrict (leg a (m+1)) (step D m)).symm.trans
        (congrArg read (h.compatible m).symm) }

def descend (hc : IsColimit c) (a : P ⟶ families D Y) (h : Strict a) :
    P ⟶ maps c.pt Y :=
  write ((isColimitOfPreserves (tensorLeft P) hc).desc (asCocone a h))

theorem descend_leg (hc : IsColimit c) (a : P ⟶ families D Y) (h : Strict a) (i : ℕ) :
    descend hc a h ≫ Spaces.restrict (c.ι.app i) Y = leg a i := by
  apply read_inj
  rw [read_restrict,descend,read_write]
  exact (isColimitOfPreserves (tensorLeft P) hc).fac (asCocone a h) i

theorem joint (hc : IsColimit c) {a b : P ⟶ maps c.pt Y}
    (h : ∀ i, a ≫ Spaces.restrict (c.ι.app i) Y = b ≫ Spaces.restrict (c.ι.app i) Y) :
    a = b := by
  apply read_inj
  apply (isColimitOfPreserves (tensorLeft P) hc).hom_ext
  intro i
  exact (read_restrict a (c.ι.app i)).symm.trans
    ((congrArg read (h i)).trans (read_restrict b (c.ι.app i)))

end GLCFoundations.Spaces.Straight
