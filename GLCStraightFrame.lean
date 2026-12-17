import GLCStraightKan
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

def frame (X : SSet.{u}) : ((X ⊗ I) ⊗ I : SSet).Subcomplex := wall (Rim X)

def row (X : SSet.{u}) (i : Fin 2) : X ⊗ I ⟶ (frame X : SSet) where
  app t x := ⟨((x.1,clock t i),x.2),Or.inl ⟨i,rfl⟩⟩
  naturality _ _ _ := by funext x;exact Subtype.ext rfl

def col (X : SSet.{u}) (i : Fin 2) : X ⊗ I ⟶ (frame X : SSet) where
  app t x := ⟨(x,clock t i),Or.inr ⟨i,rfl⟩⟩
  naturality _ _ _ := by funext x;exact Subtype.ext rfl

theorem frame_ext {a b : (frame X : SSet) ⟶ Y}
    (ha : ∀ i, row X i ≫ a = row X i ≫ b)
    (hb : ∀ i, col X i ≫ a = col X i ≫ b) : a = b := by
  apply NatTrans.ext
  funext t z
  obtain ⟨⟨⟨x,u⟩,v⟩,⟨i,e⟩|⟨i,e⟩⟩ := z
  · change u = clock t i at e
    subst u
    exact congrFun (NatTrans.congr_app (ha i) t) (x,v)
  change v = clock t i at e
  subst v
  exact congrFun (NatTrans.congr_app (hb i) t) (x,u)

theorem paste (a b : Fin 2 → (X ⊗ I ⟶ Y))
    (e : ∀ i j, endpoint X j ≫ a i = endpoint X i ≫ b j) :
    ∃ w : (frame X : SSet) ⟶ Y, (∀ i, row X i ≫ w = a i) ∧ ∀ i, col X i ≫ w = b i := by
  let f (t) (z : (frame X).obj t) := if h : z.val.1 ∈ (Rim X).obj t then
    (a (Cylinder.side h)).app t (z.val.1.1,z.val.2) else
    (b (Cylinder.side (z.property.resolve_left h))).app t z.val.1
  have l (t) (z : (frame X).obj t) i (h : z.val.1.2 = clock t i) :
      f t z = (a i).app t (z.val.1.1,z.val.2) := by
    unfold f
    rw [dif_pos (show z.val.1 ∈ (Rim X).obj t from ⟨i,h⟩),Cylinder.side_eq _ h]
  have r (t) (z : (frame X).obj t) i (h : z.val.2 = clock t i) :
      f t z = (b i).app t z.val.1 := by
    unfold f
    split
    next q =>
      rw [h]
      exact (congrFun (NatTrans.congr_app (e (Cylinder.side q) i) t) z.val.1.1).trans
        (congrArg (fun j => (b i).app t (z.val.1.1,j)) q.choose_spec.symm)
    next q => rw [Cylinder.side_eq _ h]
  refine ⟨{app := f,naturality := ?_},
    fun i => NatTrans.ext (funext fun t => funext fun x => l t ((row X i).app t x) i rfl),
    fun i => NatTrans.ext (funext fun t => funext fun x => r t ((col X i).app t x) i rfl)⟩
  intro t s φ
  funext z
  change f s ((frame X : SSet).map φ z) = Y.map φ (f t z)
  rcases z.property with ⟨i,h⟩|⟨i,h⟩
  · rw [l t z i h,l s ((frame X : SSet).map φ z) i (congrArg (I.map φ) h)]
    exact congrFun ((a i).naturality φ) (z.val.1.1,z.val.2)
  rw [r t z i h,r s ((frame X : SSet).map φ z) i (congrArg (I.map φ) h)]
  exact congrFun ((b i).naturality φ) z.val.1

end GLCFoundations.Spaces.Straight
