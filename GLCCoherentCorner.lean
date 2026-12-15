import GLCCubeKan
import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# Open boxes in the long Hom of the simplicial thickening

Paths from x to y correspond to subsets of the open interval.
The open box omits one lower face. Its upper faces come from composing
paths at an interior vertex, and its lower faces come from skipping one.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
open scoped MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Corner
open GLCFoundations.Cube

variable {J : Type u} [LinearOrder J] {x y : J}

abbrev pt (x : J) : SimplicialThickening J := x
abbrev paths (x y : J) := sHom (pt x) (pt y)

private def path (h : x ≤ y) (U : Set (Set.Ioo x y)) : pt x ⟶ pt y where
  I := {j | j = x ∨ j = y ∨ ∃ hj : j ∈ Set.Ioo x y, ⟨j,hj⟩ ∈ U}
  left := .inl rfl
  right := .inr (.inl rfl)
  left_le := by
    rintro j (rfl | rfl | ⟨hj,_⟩)
    · exact le_rfl
    · exact h
    · exact hj.1.le
  le_right := by
    rintro j (rfl | rfl | ⟨hj,_⟩)
    · exact h
    · exact le_rfl
    · exact hj.2.le

private def read (x y : J) : paths x y ⟶ cube (Set.Ioo x y) where
  app _ z := {
    toFun l := {i | i.val ∈ (z.obj l).I}
    monotone' := fun _ _ h _ hi => (z.map (homOfLE h)).1.1 hi }
  naturality _ _ _ := rfl

private def write (h : x ≤ y) : cube (Set.Ioo x y) ⟶ paths x y where
  app _ z := {
    obj l := path h (z l)
    map {i j} f := by
      refine ⟨⟨?_⟩⟩
      rintro k (rfl|rfl|⟨hk,hk'⟩)
      · exact (path h (z j)).left
      · exact (path h (z j)).right
      · exact Or.inr (.inr ⟨hk,z.monotone (leOfHom f) hk'⟩)
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }
  naturality _ _ _ := by
    funext z
    exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The actual simplicial Hom in the thickening is the cube on the
interior vertices. A bit records membership in each path of a flag. -/
def pathsIso (h : x ≤ y) : paths x y ≅ cube (Set.Ioo x y) where
  hom := read x y
  inv := write h
  hom_inv_id := by
    apply NatTrans.ext
    funext m z
    refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    apply SimplicialThickening.hom_ext
    intro j
    change (j = x ∨ j = y ∨ ∃ _ : j ∈ Set.Ioo x y, j ∈ (z.obj i).I) ↔ j ∈ (z.obj i).I
    constructor
    · rintro (rfl|rfl|⟨_,hj⟩)
      · exact (z.obj i).left
      · exact (z.obj i).right
      · exact hj
    · intro hj
      rcases ((z.obj i).left_le j hj).eq_or_lt with e|hx
      · exact .inl e.symm
      rcases ((z.obj i).le_right j hj).eq_or_lt with e|hy
      · exact .inr (.inl e)
      exact .inr (.inr ⟨⟨hx,hy⟩,hj⟩)
  inv_hom_id := by
    apply NatTrans.ext
    funext m z
    refine OrderHom.ext _ _ (funext fun i => Set.ext fun j => ?_)
    change (j.val = x ∨ j.val = y ∨ ∃ hj : j.val ∈ Set.Ioo x y, ⟨j.val,hj⟩ ∈ z i) ↔ j ∈ z i
    exact ⟨fun h => (h.resolve_left j.property.1.ne').resolve_left j.property.2.ne |>.choose_spec,
      fun hj => .inr (.inr ⟨j.property,hj⟩)⟩

variable (k : Set.Ioo x y)

/-- All upper faces together with the lower faces other than the one
at the specified interior vertex. -/
def box : (paths x y).Subcomplex where
  obj _ := {z | (∃ j : Set.Ioo x y, ∀ l, j.val ∈ (z.obj l).I) ∨
    ∃ j : Set.Ioo x y, j ≠ k ∧ ∀ l, j.val ∉ (z.obj l).I}
  map θ z := by
    rintro (⟨j,h⟩|⟨j,hj,h⟩)
    · exact .inl ⟨j,fun l => h (θ.unop.toOrderHom l)⟩
    · exact .inr ⟨j,hj,fun l => h (θ.unop.toOrderHom l)⟩

theorem mem_box (m : SimplexCategoryᵒᵖ) (z : (paths x y).obj m) :
    z ∈ (box k).obj m ↔
      (pathsIso (k.property.1.trans k.property.2).le).hom.app m z ∈ (corner k).obj m := by
  constructor
  · rintro (⟨j,h⟩|⟨j,hj,h⟩)
    · exact .inl ⟨j,by rintro _ ⟨l,rfl⟩; exact h l⟩
    · exact .inr ⟨j,hj,by rintro _ ⟨l,rfl⟩; exact h l⟩
  · rintro (⟨j,h⟩|⟨j,hj,h⟩)
    · exact .inl ⟨j,fun l => h _ ⟨l,rfl⟩⟩
    · exact .inr ⟨j,hj,fun l => h _ ⟨l,rfl⟩⟩

/-- The missing-face inclusion in the long Hom admits extension into
any Kan complex. Only the open interval needs to be finite. -/
theorem extend [Finite (Set.Ioo x y)] {Y : SSet.{u}} [SSet.KanComplex Y]
    (f : (box k : SSet) ⟶ Y) :
    ∃ g : paths x y ⟶ Y, (box k).ι ≫ g = f := by
  let e := pathsIso (k.property.1.trans k.property.2).le
  have inv (m) (z : (corner k).obj m) : e.inv.app m z.val ∈ (box k).obj m := by
    apply (mem_box k _ _).mpr
    have h : e.hom.app m (e.inv.app m z.val) = z.val :=
      congrFun (NatTrans.congr_app e.inv_hom_id m) z.val
    change e.hom.app m (e.inv.app m z.val) ∈ (corner k).obj m
    rw [h]
    exact z.property
  let u : (corner k : SSet) ⟶ (box k : SSet) :=
    { app := fun m z => ⟨_,inv m z⟩
      naturality := by
        intro m l θ
        funext z
        exact Subtype.ext (congrFun (e.inv.naturality θ) z.val) }
  obtain ⟨g,hg⟩ := Cube.extend k (u ≫ f)
  refine ⟨e.hom ≫ g, ?_⟩
  apply NatTrans.ext
  funext m z
  let w : (corner k).obj m := ⟨_,(mem_box k _ _).mp z.property⟩
  refine (congrFun (NatTrans.congr_app hg m) w).trans ?_
  exact congrArg (f.app m) (show u.app m w = z from
    Subtype.ext (congrFun (NatTrans.congr_app e.hom_inv_id m) z.val))

/-- An upper face of the cube is exactly the image of enriched
composition at the corresponding interior vertex. -/
theorem upper (m : SimplexCategoryᵒᵖ) (z : (paths x y).obj m) :
    (∀ l, k.val ∈ (z.obj l).I) ↔
    ∃ a : (paths x k.val).obj m, ∃ b : (paths k.val y).obj m,
      (sHomComp (pt x) (pt k.val) (pt y)).app m (a,b) = z := by
  constructor
  · intro hz
    let a : (paths x k.val).obj m := {
      obj l := {
        I := {j | j ∈ (z.obj l).I ∧ j ≤ k.val}
        left := ⟨(z.obj l).left,k.property.1.le⟩
        right := ⟨hz l,le_rfl⟩
        left_le j h := (z.obj l).left_le j h.1
        le_right _ h := h.2 }
      map f := ⟨⟨fun _ h => ⟨(z.map f).1.1 h.1,h.2⟩⟩⟩
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
    let b : (paths k.val y).obj m := {
      obj l := {
        I := {j | j ∈ (z.obj l).I ∧ k.val ≤ j}
        left := ⟨hz l,le_rfl⟩
        right := ⟨(z.obj l).right,k.property.2.le⟩
        left_le _ h := h.2
        le_right j h := (z.obj l).le_right j h.1 }
      map f := ⟨⟨fun _ h => ⟨(z.map f).1.1 h.1,h.2⟩⟩⟩
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
    refine ⟨a,b,CategoryTheory.Functor.ext (fun l => ?_) (fun _ _ _ => Subsingleton.elim _ _)⟩
    apply SimplicialThickening.hom_ext
    intro j
    change (j ∈ (z.obj l).I ∧ j ≤ k.val ∨ j ∈ (z.obj l).I ∧ k.val ≤ j) ↔ _
    exact ⟨fun h => h.elim And.left And.left,fun h => (le_total j k.val).imp
      (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)⟩
  · rintro ⟨a,b,rfl⟩ l
    exact Or.inl (a.obj l).right

section Omit
variable {K : Type u} [LinearOrder K]

/-- If an embedding omits just one vertex, its map on flags has
precisely the corresponding lower face as its image. -/
theorem lower (ρ : J →o K) (strict : StrictMono ρ) (v : K)
    (range : ∀ t, (∃ j, ρ j = t) ↔ t ≠ v)
    (m : SimplexCategoryᵒᵖ) (z : (paths (ρ x) (ρ y)).obj m) :
    (∀ l, v ∉ (z.obj l).I) ↔ ∃ a : (paths x y).obj m,
      ((SimplicialThickening.functor ρ).map (pt x) (pt y)).app m a = z := by
  constructor
  · intro hz
    let a : (paths x y).obj m := {
      obj l := {
        I := {j | ρ j ∈ (z.obj l).I}
        left := (z.obj l).left
        right := (z.obj l).right
        left_le j h := strict.le_iff_le.mp ((z.obj l).left_le _ h)
        le_right j h := strict.le_iff_le.mp ((z.obj l).le_right _ h) }
      map f := ⟨⟨fun _ h => (z.map f).1.1 h⟩⟩
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
    refine ⟨a,CategoryTheory.Functor.ext (fun l => ?_) (fun _ _ _ => Subsingleton.elim _ _)⟩
    apply SimplicialThickening.hom_ext
    intro j
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hj
      obtain ⟨t,ht⟩ := (range j).mpr (fun e => hz l (e ▸ hj))
      exact ⟨t,show ρ t ∈ (z.obj l).I from ht.symm ▸ hj,ht⟩
  · rintro ⟨a,rfl⟩ l ⟨t,_,ht⟩
    exact (range v).mp ⟨t,ht⟩ rfl

end Omit

/-- The actual corner inclusion has the left lifting property against
the terminal map of any Kan simplicial set. -/
theorem hasLiftingProperty [Finite (Set.Ioo x y)] (Y : SSet.{u}) [SSet.KanComplex Y] :
    HasLiftingProperty (box k).ι (Limits.terminal.from Y) := by
  constructor
  intro f _ _
  obtain ⟨g,hg⟩ := extend k f
  exact CommSq.HasLift.mk' ⟨g,hg,Limits.terminalIsTerminal.hom_ext _ _⟩

section Simplex

/-- The indices of the thickening of the standard n-simplex. -/
abbrev V (n : ℕ) := ULift.{u} (Fin (n+1))
abbrev first (n : ℕ) : V.{u} n := ULift.up 0
abbrev last (n : ℕ) : V.{u} n := ULift.up (Fin.last n)
abbrev interior (n : ℕ) := Set.Ioo (first.{u} n) (last n)
abbrev long (n : ℕ) := paths (first.{u} n) (last n)

variable {n : ℕ}

def skipIndex (j : interior.{u} (n+1)) : V.{u} n →o V.{u} (n+1) :=
  (SimplexCategory.δ j.val.down).toOrderHom.uliftMap

private theorem skip_first (j : interior.{u} (n+1)) :
    skipIndex j (first n) = first (n+1) :=
  congrArg ULift.up (Fin.succAbove_ne_zero_zero (show j.val.down ≠ 0 from
    fun h => j.property.1.ne' (ULift.ext _ _ h)))

private theorem skip_last (j : interior.{u} (n+1)) :
    skipIndex j (last n) = last (n+1) :=
  congrArg ULift.up (Fin.succAbove_ne_last_last (show j.val.down ≠ _ from
    fun h => j.property.2.ne (ULift.ext _ _ h)))

private def changeEnds {S : SSet.{u}} {x' y' : J} (hx : x = x') (hy : y = y')
    (f : S ⟶ paths x y) : S ⟶ paths x' y' :=
  f ≫ eqToHom (congrArg₂ paths hx hy)

/-- The map on long Hom objects induced by the actual j-th coface,
with its endpoints identified using the fact that j is interior. -/
def skip (j : interior.{u} (n+1)) : long.{u} n ⟶ long (n+1) :=
  changeEnds (skip_first j) (skip_last j)
    ((SimplicialThickening.functor (skipIndex j)).map (pt (first n)) (pt (last n)))

private theorem range_changeEnds {S : SSet.{u}} {x' y' : J} (hx : x = x') (hy : y = y')
    (f : S ⟶ paths x y) (v : J) (m : SimplexCategoryᵒᵖ)
    (h : ∀ z : (paths x y).obj m, (∀ l, v ∉ (z.obj l).I) ↔ ∃ a, f.app m a = z)
    (z : (paths x' y').obj m) :
    (∀ l, v ∉ (z.obj l).I) ↔ ∃ a, (changeEnds hx hy f).app m a = z := by
  subst x' y'
  exact h z

theorem skip_range (j : interior.{u} (n+1)) (m : SimplexCategoryᵒᵖ)
    (z : (long.{u} (n+1)).obj m) :
    (∀ l, j.val ∉ (z.obj l).I) ↔ ∃ a, (skip j).app m a = z := by
  have hs : StrictMono (skipIndex j) := by
    intro a b hab
    exact (Fin.succAboveOrderEmb j.val.down).strictMono (show a.down < b.down from hab)
  have hr (t : V.{u} (n+1)) : (∃ i, skipIndex j i = t) ↔ t ≠ j.val := by
    constructor
    · rintro ⟨i,rfl⟩ h
      exact Fin.succAbove_ne j.val.down i.down (congrArg ULift.down h)
    · intro h
      obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq
        (show t.down ≠ j.val.down from fun he => h (ULift.ext _ _ he))
      exact ⟨ULift.up a,ULift.ext _ _ ha⟩
  exact range_changeEnds (skip_first j) (skip_last j) _ _ m
    (lower (skipIndex j) hs j.val hr m) z

/-- Index the composition faces by all interior vertices and the
deletion faces by interior vertices other than k. -/
abbrev Face (k : interior.{u} (n+1)) :=
  interior.{u} (n+1) ⊕ {j : interior.{u} (n+1) // j ≠ k}

variable {r : interior.{u} (n+1)}

def source : Face r → SSet.{u}
  | .inl j => paths (first (n+1)) j.val ⊗ paths j.val (last (n+1))
  | .inr _ => long n

def faceMap : ∀ i : Face r, source i ⟶ long (n+1)
  | .inl j => sHomComp (pt (first (n+1))) (pt j.val) (pt (last (n+1)))
  | .inr j => skip j.val

/-- In every simplicial degree the corner is the union of the images
of the actual composition maps and the indicated cofaces. -/
theorem cover (r : interior.{u} (n+1)) (m : SimplexCategoryᵒᵖ)
    (z : (long.{u} (n+1)).obj m) :
    z ∈ (box r).obj m ↔ ∃ i : Face r, ∃ a, (faceMap i).app m a = z := by
  constructor
  · rintro (⟨j,h⟩|⟨j,hj,h⟩)
    · obtain ⟨a,b,hab⟩ := (upper j m z).mp h
      exact ⟨.inl j,(a,b),hab⟩
    · exact ⟨.inr ⟨j,hj⟩,(skip_range j m z).mp h⟩
  · rintro ⟨j,a,ha⟩
    cases j with
    | inl i => exact .inl ⟨i,(upper i m z).mpr ⟨a.1,a.2,ha⟩⟩
    | inr i => exact .inr ⟨i.val,i.property,(skip_range i.val m z).mpr ⟨a,ha⟩⟩

/-- Agreement on the overlaps of the prescribed faces, including
degenerate flags in arbitrary simplicial degree. -/
def Agree {Y : SSet.{u}} (f : ∀ i : Face r, source i ⟶ Y) : Prop :=
  ∀ (i j : Face r) (m : SimplexCategoryᵒᵖ) (a : (source i).obj m) (b : (source j).obj m),
    (faceMap i).app m a = (faceMap j).app m b → (f i).app m a = (f j).app m b

/-- For an inner horn of dimension n+1, any compatible prescription
on the composition and retained coface maps extends to the long Hom.
Only the target of these maps needs to be Kan. -/
theorem fill {Y : SSet.{u}} [SSet.KanComplex Y] (f : ∀ i : Face r, source i ⟶ Y)
    (h : Agree f) :
    ∃ g : long.{u} (n+1) ⟶ Y, ∀ i : Face r, faceMap i ≫ g = f i := by
  have hc (m) (z : (box r).obj m) := (cover r m z.val).mp z.property
  choose i a ha using hc
  let b : (box r : SSet) ⟶ Y := {
    app m z := (f (i m z)).app m (a m z)
    naturality := by
      intro m l θ
      funext z
      let w := (box r : SSet).map θ z
      refine Eq.trans ?_ (congrFun ((f (i m z)).naturality θ) (a m z))
      apply h
      refine (ha l w).trans ?_
      exact ((congrFun ((faceMap (i m z)).naturality θ) (a m z)).trans
        (congrArg ((long (n+1)).map θ) (ha m z))).symm }
  obtain ⟨g,hg⟩ := extend r b
  refine ⟨g,fun j => ?_⟩
  apply NatTrans.ext
  funext m x
  let z : (box r).obj m := ⟨_,(cover r m _).mpr ⟨j,x,rfl⟩⟩
  exact (congrFun (NatTrans.congr_app hg m) z).trans (h _ _ m _ _ (ha m z))

end Simplex
end GLCFoundations.CoherentNerve.Corner
