import GLCStraightRetract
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

abbrev Rim (P : SSet.{u}) := Cylinder.sides P

def ends (f : Fin 2 → (P ⟶ Y)) : (Rim P : SSet) ⟶ Y where
  app t x := (f (Cylinder.side x.property)).app t x.val.1
  naturality := by
    intro t s φ
    funext x
    have e : Cylinder.side ((Rim P).map φ x.property) = Cylinder.side x.property :=
      Cylinder.side_eq _ (congrArg (I.map φ) x.property.choose_spec)
    change (f (Cylinder.side ((Rim P).map φ x.property))).app s _ = _
    rw [e]
    exact congrFun ((f _).naturality φ) x.val.1

def side (P : SSet.{u}) (i : Fin 2) : P ⟶ (Rim P : SSet) where
  app t x := ⟨(x,clock t i),i,rfl⟩
  naturality _ _ _ := by funext x;exact Subtype.ext rfl

theorem side_ends (f : Fin 2 → (P ⟶ Y)) (i) : side P i ≫ ends f = f i := by
  apply NatTrans.ext
  funext t x
  exact congrArg (fun j => (f j).app t x)
    (Cylinder.side_eq ((side P i).app t x).property (j := i) rfl)

theorem side_ext {a b : (Rim P : SSet) ⟶ Y}
    (h : ∀ i, side P i ≫ a = side P i ≫ b) : a = b := by
  apply NatTrans.ext
  funext t x
  obtain ⟨⟨z,v⟩,i,e⟩ := x
  change v = clock t i at e
  subst v
  exact congrFun (NatTrans.congr_app (h i) t) z

def Hom (a b : X ⟶ Y) : Prop :=
  ∃ h : X ⊗ I ⟶ Y, endpoint _ 0 ≫ h = a ∧ endpoint _ 1 ≫ h = b

variable {f g h : X ⟶ Y}

theorem Hom.pre (e : Hom f g) (a : P ⟶ X) : Hom (a ≫ f) (a ≫ g) := by
  obtain ⟨H,rfl,rfl⟩ := e
  exact ⟨a ▷ I ≫ H,rfl,rfl⟩

theorem Hom.post (e : Hom f g) (a : Y ⟶ P) : Hom (f ≫ a) (g ≫ a) := by
  obtain ⟨H,rfl,rfl⟩ := e
  exact ⟨H ≫ a,rfl,rfl⟩

/-- A fork can be completed by extending a cylinder on both endpoints. -/
theorem Hom.fork [SSet.KanComplex Y] (e : Hom f g) (d : Hom f h) : Hom h g := by
  obtain ⟨a,ea,ra⟩ := e
  obtain ⟨b,eb,rb⟩ := d
  obtain ⟨w,_,q⟩ := square (⊥ : X.Subcomplex) a b (ea.trans eb.symm)
    (fun _ x => False.elim x.property) (fun _ x => False.elim x.property)
  obtain ⟨low,hi,_⟩ := q
  have l : endpoint X 0 ≫ endpoint _ 1 ≫ w = h :=
    (congrArg (fun m => endpoint X 1 ≫ m) low).trans rb
  have r : endpoint X 1 ≫ endpoint _ 1 ≫ w = g :=
    (congrArg (fun m => endpoint X 1 ≫ m) hi).trans ra
  exact ⟨endpoint _ 1 ≫ w,l,r⟩

theorem Hom.symm [SSet.KanComplex Y] (e : Hom f g) : Hom g f :=
  Hom.fork (f := f) (g := f) ⟨fst _ ≫ f,rfl,rfl⟩ e

theorem Hom.trans [SSet.KanComplex Y] (e : Hom f g) (d : Hom g h) : Hom f h :=
  Hom.fork d e.symm

end GLCFoundations.Spaces.Straight
