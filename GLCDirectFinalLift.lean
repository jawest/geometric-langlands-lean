import GLCApexFillBatches
import GLCStairsTime
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.DirectFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open EndpointPath (I hold)
open PathExtension (endpoint)
open FiniteSubcomplex.Envelope
open FilteredField
variable {K S T E : SSet.{u+1}} {A : T.Subcomplex} {B U V W : K.Subcomplex}
  {p : E ⟶ K} {t s : SimplexCategoryᵒᵖ}

/-- The prescribed lift on the union of the old region and a parameter wall. -/
structure Rim (p : E ⟶ K) (B U : K.Subcomplex) (A : T.Subcomplex) where
  val : ∀ {t} (x : K.obj t), x ∈ U.obj t → ∀ y : T.obj t, x ∈ B.obj t ∨ y ∈ A.obj t → E.obj t
  nat : ∀ {t s} (φ : t ⟶ s) x h y a,
    val (K.map φ x) (U.map φ h) (T.map φ y) (a.imp (fun i => B.map φ i) (fun i => A.map φ i)) =
      E.map φ (val x h y a)
  lies : ∀ {t} x h y a, p.app t (val x h y a) = x

structure Sol (w : Rim p B U A) (V : K.Subcomplex) where
  le : V ≤ U
  val : ∀ {t} (x : K.obj t), x ∈ V.obj t → T.obj t → E.obj t
  nat : ∀ {t s} (φ : t ⟶ s) x h y,
    val (K.map φ x) (V.map φ h) (T.map φ y) = E.map φ (val x h y)
  lies : ∀ {t} x h y, p.app t (val x h y) = x
  fixed : ∀ {t} x h y a, val x h y = w.val x (le t h) y a

def Good (B U : K.Subcomplex) : Prop :=
  ∀ {E : SSet.{u+1}} {p : E ⟶ K}, Cylinder.Left p →
    ∀ {T : SSet.{u+1}} {A : T.Subcomplex} (w : Rim p B U A), Nonempty (Sol w U)

variable {w : Rim p B U A}

def Rim.trim (w : Rim p B U A) (e : V ≤ U) : Rim p B V A where
  val x h y a := w.val x (e _ h) y a
  nat φ x _ y a := w.nat φ x _ y a
  lies x _ y a := w.lies x _ y a

theorem solve (g : Good B V) (hp : Cylinder.Left p) (w : Rim p B U A) (e : V ≤ U) :
    Nonempty (Sol w V) := by
  obtain ⟨v⟩ := g hp (w.trim e)
  exact ⟨⟨e,v.val,v.nat,v.lies,v.fixed⟩⟩

def ends (A : T.Subcomplex) : (T ⊗ I : SSet).Subcomplex where
  obj t z := z.1 ∈ A.obj t ∨ z ∈ (Cylinder.sides T).obj t
  map φ _ a := a.imp (fun i => A.map φ i) (fun i => (Cylinder.sides T).map φ i)

theorem path (hp : Cylinder.Left p) (g : Good B V) (v : Fin 2 → Sol w V) :
    ∃ H : (V : SSet) ⊗ T ⊗ I ⟶ E,
      (∀ t (x : V.obj t) y i, p.app t (H.app t (x,y,i)) = x.val) ∧
      (∀ t (x : V.obj t) y j, H.app t (x,y,clock t j) = (v j).val x.val x.property y) ∧
      ∀ t (x : V.obj t) y i (a : x.val ∈ B.obj t ∨ y ∈ A.obj t),
        H.app t (x,y,i) = w.val x.val ((v 0).le _ x.property) y a := by
  let e := (v 0).le
  let f (t) (x : K.obj t) (h : x ∈ V.obj t) (z : (T ⊗ I : SSet).obj t)
      (a : x ∈ B.obj t ∨ z ∈ (ends A).obj t) :=
    if b : x ∈ B.obj t ∨ z.1 ∈ A.obj t then w.val x (e _ h) z.1 b else
      (v (Cylinder.side ((a.resolve_left (fun l => b (.inl l))).resolve_left
        (fun l => b (.inr l))))).val x h z.1
  have side t x h z a (l : z ∈ (Cylinder.sides T).obj t) :
      f t x h z a = (v (Cylinder.side l)).val x h z.1 := by
    unfold f
    split
    next b => exact ((v _).fixed x h _ b).symm
    rfl
  have datum : ∃ r : Rim p B V (ends A), ∀ t x h z a, r.val x h z a = f t x h z a := by
    refine ⟨⟨fun {t} => f t,?_,?_⟩,fun _ _ _ _ _ => rfl⟩
    · intro t s φ x h z a
      dsimp only
      by_cases b : x ∈ B.obj t ∨ z.1 ∈ A.obj t
      · unfold f
        have g : K.map φ x ∈ B.obj s ∨ ((T ⊗ I : SSet).map φ z).1 ∈ A.obj s :=
          b.imp (fun i => B.map φ i) (fun i => A.map φ i)
        rw [dif_pos b,dif_pos g]
        exact w.nat φ _ _ _ _
      have l : z ∈ (Cylinder.sides T).obj t :=
        (a.resolve_left (fun j => b (.inl j))).resolve_left (fun j => b (.inr j))
      rw [side _ _ _ _ a l,side _ _ _ _ (.inr (.inr ((Cylinder.sides T).map φ l))) ((Cylinder.sides T).map φ l),
        Cylinder.side_eq _ (congrArg (I.map φ) l.choose_spec)]
      exact (v _).nat _ _ _ _
    intro t x h z a
    dsimp only [f]
    split
    · exact w.lies _ _ _ _
    exact (v _).lies _ _ _
  obtain ⟨r,hr⟩ := datum
  obtain ⟨u⟩ := g hp r
  refine ⟨{app := fun _ z => u.val z.1.val z.1.property z.2
           naturality := fun _ _ φ => funext fun z => u.nat φ _ _ _},
    fun _ _ _ _ => u.lies _ _ _,?_,?_⟩
  · intro t x y j
    have l : (y,clock t j) ∈ (Cylinder.sides T).obj t := ⟨j,rfl⟩
    refine (u.fixed _ _ _ (.inr (.inr l))).trans ((hr _ _ _ _ (.inr (.inr l))).trans ((side _ _ _ _ (.inr (.inr l)) l).trans ?_))
    rw [Cylinder.side_eq l (j:=j) rfl]
  intro t x y i a
  exact (u.fixed _ _ _ (a.imp_right Or.inl)).trans ((hr _ _ _ _ (a.imp_right Or.inl)).trans (dif_pos a))

end GLCFoundations.DirectFinal
