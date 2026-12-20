import GLCJoinedInitial
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace GLCFoundations.Spaces.Resolution
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open EndpointPath (I)
open PathExtension (endpoint)
variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {t r q : SimplexCategoryᵒᵖ}
  {P X Y : SSet.{u}} {i j l : Finset J}

/-- Each simplex carries a stage of origin. A face may have an
earlier stage, with its image prescribed by the transition. -/
structure Tag (D : Finset J ⥤ Kan.{u}) (t : SimplexCategoryᵒᵖ) where
  atS : Finset J
  val : (D.obj atS).val.obj t

def Tag.cast (x : Tag D t) (h : x.atS ≤ i) : (D.obj i).val.obj t :=
  (D.map (homOfLE h)).app t x.val

theorem Tag.same (x : Tag D t) : x.cast le_rfl = x.val := by
  unfold cast
  rw [show homOfLE (le_refl x.atS) = 𝟙 _ from Subsingleton.elim _ _,D.map_id]
  rfl

theorem Tag.twice (x : Tag D t) (h : x.atS ≤ i) (e : i ≤ j) :
    (D.map (homOfLE e)).app t (x.cast h) = x.cast (h.trans e) := by
  change ((D.map (homOfLE h) ≫ D.map (homOfLE e)) : D.obj x.atS ⟶ D.obj j).app t x.val = _
  rw [← D.map_comp]
  rfl

def Tag.Faces (x : Tag D t) (f : t ⟶ r) (y : Tag D r) :=
  ∃ h : y.atS ≤ x.atS, y.cast h = (D.obj x.atS).val.map f x.val

theorem Tag.commute {x : Tag D t} {y : Tag D r} {f : t ⟶ r}
    (a : x.Faces f y) (h : x.atS ≤ i) :
    y.cast (a.choose.trans h) = (D.obj i).val.map f (x.cast h) := by
  rw [← y.twice a.choose h,a.choose_spec]
  exact congrFun ((D.map (homOfLE h)).naturality f) _

@[ext] structure Frame (D : Finset J ⥤ Kan.{u}) (t : SimplexCategoryᵒᵖ) where
  read : ∀ {r}, (t ⟶ r) → Tag D r
  law : ∀ {r q} (f : t ⟶ r) (g : r ⟶ q), (read f).Faces g (read (f ≫ g))

def all (D : Finset J ⥤ Kan.{u}) : SSet.{u} where
  obj := Frame D
  map f x := ⟨fun g => x.read (f ≫ g),fun g k => by dsimp only;rw [← assoc];exact x.law _ _⟩
  map_id _ := by funext x;apply Frame.ext;funext _ f;exact congrArg x.read (id_comp f)
  map_comp f g := by funext x;apply Frame.ext;funext _ h;exact congrArg x.read (assoc f g h)

abbrev tag (x : (all D).obj t) := Frame.read x (𝟙 t)
theorem read_map (x : (all D).obj t) (f : t ⟶ r) (g : r ⟶ q) :
    Frame.read ((all D).map f x) g = Frame.read x (f ≫ g) := rfl

theorem tag_map (x : (all D).obj t) (f : t ⟶ r) :
    tag ((all D).map f x) = Frame.read x f :=
  congrArg (Frame.read x) (comp_id _)

theorem faces (x : (all D).obj t) (f : t ⟶ r) :
    (tag x).Faces f (tag ((all D).map f x)) := by
  rw [tag_map]
  simpa only [id_comp] using Frame.law x (𝟙 _) f

def part (D : Finset J ⥤ Kan.{u}) (i : Finset J) : (all D).Subcomplex where
  obj _ x := (tag x).atS ≤ i
  map f x h := (faces x f).choose.trans h

def drop (D : Finset J ⥤ Kan.{u}) (i : Finset J) :
    (part D i : SSet) ⟶ (D.obj i).val where
  app _ x := (tag x.val).cast x.property
  naturality _ _ f := funext fun x => Tag.commute (faces x.val f) x.property

def label (a : X ⟶ all D) (x : X.obj t) := tag (a.app t x)
theorem label_law (a : X ⟶ all D) (x : X.obj t) (f : t ⟶ r) :
    (label a x).Faces f (label a (X.map f x)) := by
  unfold label
  rw [FunctorToTypes.naturality]
  exact faces _ _

/-- Assigning compatible tags to all simplices reconstructs the entire
simplicial map, with all parameter restrictions. -/
def form (z : ∀ t, X.obj t → Tag D t)
    (e : ∀ {t r} (x : X.obj t) (f : t ⟶ r), (z t x).Faces f (z r (X.map f x))) :
    X ⟶ all D where
  app t x := ⟨fun {r} f => z r (X.map f x),fun f g => by
    dsimp only;rw [FunctorToTypes.map_comp_apply];exact e _ _⟩
  naturality := by
    intro t r f
    funext x
    apply Frame.ext
    funext q g
    exact congrArg (z q) (FunctorToTypes.map_comp_apply X f g x).symm

theorem tag_form (z : ∀ t, X.obj t → Tag D t)
    (e : ∀ {t r} (x : X.obj t) (f : t ⟶ r), (z t x).Faces f (z r (X.map f x)))
    (x : X.obj t) : tag ((form z e).app t x) = z t x :=
  congrArg (z t) (FunctorToTypes.map_id_apply X x)

theorem detect {a b : X ⟶ all D} (e : ∀ t x, label a x = label b (t:=t) x) : a = b := by
  ext t x : 2
  apply Frame.ext
  funext r f
  have h := e r (X.map f x)
  unfold label at h
  rw [FunctorToTypes.naturality,FunctorToTypes.naturality,tag_map,tag_map] at h
  exact h

def Fills (p : X ⟶ Y) :=
  ∀ {P : SSet.{u}} (B : P.Subcomplex) (a : (B : SSet) ⟶ X) (b : P ⟶ Y),
    a ≫ p = B.ι ≫ b → ∃ g : P ⟶ X, B.ι ≫ g = a ∧ g ≫ p = b

theorem local_fills (D : Finset J ⥤ Kan.{u}) (i) : Fills (drop D i) := by
  intro P B a b h
  let u := a ≫ (part D i).ι
  let z (t) (x : P.obj t) : Tag D t :=
    if l : x ∈ B.obj t then label u ⟨x,l⟩ else ⟨i,b.app t x⟩
  have bound (t) (x : P.obj t) : (z t x).atS ≤ i := by
    unfold z
    split
    next l => exact (a.app t ⟨x,l⟩).property
    exact le_rfl
  have value (t) (x : P.obj t) : (z t x).cast (bound t x) = b.app t x := by
    unfold z at *
    split at *
    next l => exact congrFun (NatTrans.congr_app h t) ⟨x,l⟩
    exact Tag.same _
  have law {t r} (x : P.obj t) (f : t ⟶ r) :
      (z t x).Faces f (z r (P.map f x)) := by
    by_cases l : x ∈ B.obj t
    · unfold z
      rw [dif_pos l,dif_pos (show P.map f x ∈ B.obj r from B.map f l)]
      exact label_law u ⟨x,l⟩ f
    rw [show z t x = ⟨i,b.app t x⟩ from dif_neg l]
    exact ⟨bound _ _,(value _ _).trans (congrFun (b.naturality f) x)⟩
  let g : P ⟶ (part D i : SSet) := {
    app t x := ⟨(form z law).app t x,show (tag _).atS ≤ i by rw [tag_form];exact bound _ _⟩
    naturality _ _ f := funext fun x => Subtype.ext (congrFun ((form z law).naturality f) x) }
  refine ⟨g,?_,?_⟩
  · apply (cancel_mono (part D i).ι).mp
    apply detect
    intro t x
    exact (tag_form z law x.val).trans (dif_pos x.property)
  ext t x : 2
  change (tag ((form z law).app t x)).cast _ = _
  exact (show ∀ e, (tag ((form z law).app t x)).cast e = b.app t x by
    rw [tag_form]; exact fun _ => value t x) _

end GLCFoundations.Spaces.Resolution
