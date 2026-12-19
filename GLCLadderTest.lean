import GLCLadderBase
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Ladder
open scoped Classical

open Simplicial Opposite MonoidalCategory
namespace Slice
variable {B : Type u} [Category.{v} B] {F : ℕ ⥤ B} {i : B} {n m : ℕ}

abbrev Simplex (i : B) (F : ℕ ⥤ B) (n : ℕ) :=
  Σ x : ComposableArrows ℕ n, (i ⟶ F.obj (x.obj 0))

def read (q : ComposableArrows (Fiber i F) n) : Simplex i F n :=
  ⟨q ⋙ StructuredArrow.proj _ _,(q.obj 0).hom⟩

abbrev base (x : ComposableArrows ℕ n) (j : Fin (n+1)) :=
  x.map (homOfLE (Fin.zero_le j))

def expand (p : Simplex i F n) : ComposableArrows (Fiber i F) n where
  obj j := StructuredArrow.mk (T:=F) (Y:=p.1.obj j) (p.2 ≫ F.map (base p.1 j))
  map {j k} f := StructuredArrow.homMk (p.1.map f) (by
    change (p.2 ≫ F.map (base p.1 j)) ≫ F.map _ = p.2 ≫ F.map (base p.1 k)
    rw [assoc,← F.map_comp,show base p.1 j ≫ p.1.map f = base p.1 k from Subsingleton.elim _ _])
  map_id _ := thin _ _
  map_comp _ _ := thin _ _

theorem read_expand (p : Simplex i F n) : read (expand p) = p := by
  obtain ⟨x,g⟩ := p
  change (⟨x,g ≫ F.map (base x 0)⟩ : Simplex i F n) = _
  rw [show base x 0 = 𝟙 _ from Subsingleton.elim _ _,F.map_id,comp_id]

theorem expand_read (q : ComposableArrows (Fiber i F) n) : expand (read q) = q := by
  refine ComposableArrows.ext (fun j => ?_) (fun _ _ => thin _ _)
  change StructuredArrow.mk (T:=F) (Y:=(q.obj j).right)
    ((q.obj 0).hom ≫ F.map (q.map (homOfLE (Fin.zero_le j))).right) = q.obj j
  rw [StructuredArrow.w]
  rfl

def data (i : B) (F : ℕ ⥤ B) (n : ℕ) :
    ComposableArrows (Fiber i F) n ≃ Simplex i F n :=
  ⟨read,expand,expand_read,read_expand⟩

/-- A simplex of the nerve comma: a simplex of the ordinal, and a
simplex one dimension higher in the target with first vertex i and
opposite face equal to the image of that ordinal simplex. -/
@[ext] structure Flag (i : B) (F : ℕ ⥤ B) (n : ℕ) where
  x : ComposableArrows ℕ n
  y : ComposableArrows B (n+1)
  start : y.left = i
  back : y.δ₀ = x ⋙ F

def pack (p : Simplex i F n) : Flag i F n :=
  ⟨p.1,ComposableArrows.precomp (p.1 ⋙ F) p.2,rfl,rfl⟩

def unpack (q : Flag i F n) : Simplex i F n :=
  ⟨q.x,eqToHom q.start.symm ≫ q.y.map' 0 1 ≫ eqToHom
    (CategoryTheory.Functor.congr_obj q.back 0)⟩

theorem unpack_pack (p : Simplex i F n) : unpack (pack p) = p := by
  obtain ⟨x,g⟩ := p
  change (⟨x,𝟙 i ≫ g ≫ 𝟙 _⟩ : Simplex i F n) = _
  rw [id_comp,comp_id]

theorem pack_unpack (q : Flag i F n) : pack (unpack q) = q := by
  obtain ⟨x,y,s,b⟩ := q
  obtain ⟨y',j,g,rfl⟩ := y.precomp_surjective
  change j = i at s
  change y' = x ⋙ F at b
  subst j y'
  exact congrArg pack (unpack_pack (⟨x,g⟩ : Simplex i F n))

def flags (i : B) (F : ℕ ⥤ B) (n : ℕ) :
    ComposableArrows (Fiber i F) n ≃ Flag i F n :=
  (data i F n).trans ⟨pack,unpack,unpack_pack,pack_unpack⟩

/-- Adjoin a new initial vertex to a simplicial operator. -/
def plus (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m+1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun j => Fin.cases 0 (fun k => (f.toOrderHom k).succ) j, by
    intro j k h
    cases j using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ j =>
      cases k using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero j.val h)
      | succ k =>
        have a : j ≤ k := Nat.le_of_succ_le_succ h
        exact Nat.succ_le_succ (f.toOrderHom.monotone a)⟩

def actual (i : B) (F : ℕ ⥤ B) : SSet.{max u v} where
  obj t := Flag i F t.unop.len
  map {r t} g q := flags i F _ ((space i F).map g ((flags i F _).symm q))
  map_id := by
    intro r
    funext q
    exact (flags i F _).apply_symm_apply q
  map_comp := by
    intro r t v f g
    funext q
    dsimp only [types_comp_apply]
    rw [Equiv.symm_apply_apply]
    rfl

def comparison (i : B) (F : ℕ ⥤ B) :
    SSet.uliftFunctor.{u}.obj (space i F) ≅ actual i F where
  hom := {
    app t x := flags i F t.unop.len x.down
    naturality := by
      intro r t f
      funext x
      change flags _ _ _ ((space i F).map f x.down) =
        flags _ _ _ ((space i F).map f ((flags _ _ _).symm (flags _ _ _ x.down)))
      rw [Equiv.symm_apply_apply] }
  inv := {
    app t q := ULift.up ((flags i F t.unop.len).symm q)
    naturality := by
      intro r t f
      funext q
      apply ULift.ext
      exact (flags i F _).symm_apply_apply _ }
  hom_inv_id := by
    apply NatTrans.ext
    funext t x
    exact ULift.ext _ _ ((flags i F _).symm_apply_apply _)
  inv_hom_id := by
    apply NatTrans.ext
    funext t q
    exact (flags i F _).apply_symm_apply _

theorem source (g : ⦋m⦌ ⟶ ⦋n⦌) (q : Flag i F n) :
    ((actual i F).map g.op q).x = (nerve ℕ).map g.op q.x := by
  obtain ⟨x,rfl⟩ := (flags i F n).surjective q
  change (flags i F _ ((space i F).map g.op ((flags i F _).symm (flags i F _ x)))).x = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem first_map (q : ComposableArrows (Fiber i F) n) (k : Fin (n+1)) :
    (flags i F _ q).y.map (homOfLE (Fin.zero_le k.succ)) = (q.obj k).hom := by
  obtain ⟨k,h⟩ := k
  cases k with
  | zero => rfl
  | succ k =>
    exact StructuredArrow.w (q.map (homOfLE (Fin.zero_le ⟨k+1,h⟩)))

theorem target (g : ⦋m⦌ ⟶ ⦋n⦌) (q : Flag i F n) :
    ((actual i F).map g.op q).y = (nerve B).map (plus g).op q.y := by
  obtain ⟨x,rfl⟩ := (flags i F n).surjective q
  change (flags i F _ ((space i F).map g.op ((flags i F _).symm (flags i F _ x)))).y = _
  rw [Equiv.symm_apply_apply]
  refine ComposableArrows.ext_succ (n:=m) rfl rfl ?_
  rw [eqToHom_refl,id_comp,eqToHom_refl,comp_id]
  exact (first_map x (g.toOrderHom 0)).symm


abbrev project (t : SimplexCategoryᵒᵖ) (x : (actual i F).obj t) :
    (space i F).obj t := (flags i F t.unop.len).symm x

def move (H : space i F ⊗ interval ⟶ space i F) :
    actual i F ⊗ interval ⟶ actual i F where
  app t p := flags _ _ _ (H.app t (project t p.1, ULift.up p.2.down))
  naturality := by
    intro r t g
    funext p
    refine congrArg (flags i F t.unop.len) ?_
    have h : project t ((actual i F).map g p.1) = (space i F).map g (project r p.1) :=
      (flags _ _ _).symm_apply_apply _
    change H.app t (project t ((actual i F).map g p.1), _) =
      (space i F).map g ((flags i F r.unop.len).symm (flags i F _ _))
    rw [h, Equiv.symm_apply_apply]
    exact congrFun (H.naturality g) (project r p.1,ULift.up p.2.down)

def vertex (z : Fiber i F) : (actual i F) _⦋0⦌ :=
  flags _ _ _ ((nerveEquiv _).symm z)

/-- Contraction directly on pairs of actual nerve simplices. -/
theorem cylinders {z : Fiber i F} (e : Contracts z) :
    ∃ H K : actual i F ⊗ interval ⟶ actual i F,
      endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 0 ≫ K = SSet.const (vertex z) ∧
      endAt _ 1 ≫ H = endAt _ 1 ≫ K := by
  obtain ⟨H,K,a,b,c,_,_⟩ := e
  refine ⟨move H,move K,?_,?_,?_⟩
  · apply NatTrans.ext
    funext t p
    exact (congrArg (flags i F _) (congrFun (NatTrans.congr_app a t) (project t p))).trans
      ((flags i F _).apply_symm_apply _)
  · apply NatTrans.ext
    funext t p
    refine (congrArg (flags i F _) (congrFun (NatTrans.congr_app b t) (project t p))).trans ?_
    change flags i F _ _ = flags i F _ ((space i F).map _ ((flags i F 0).symm
      (flags i F 0 ((nerveEquiv _).symm z))))
    rw [Equiv.symm_apply_apply]
    rfl
  apply NatTrans.ext
  funext t p
  exact congrArg (flags i F _) (congrFun (NatTrans.congr_app c t) (project t p))

theorem criterion (J : Type u) [Category.{v} J] [IsFiltered J] [CountableCategory J]
    (j : J) :
    ∃ (z : (actual j (sequence J)) _⦋0⦌)
      (H K : actual j (sequence J) ⊗ interval ⟶ actual j (sequence J)),
      endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 0 ≫ K = SSet.const z ∧
      endAt _ 1 ≫ H = endAt _ 1 ≫ K := by
  obtain ⟨⟨z⟩,h⟩ := comma J j
  exact ⟨vertex z,cylinders (h z)⟩

/-- The actual indexing map at the universe of the field-complex nerve.
For u = 0 this uses exactly TailChart.onShape's formula. -/
def inclusion (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J] :
    SSet.uliftFunctor.{u+1}.obj (nerve ℕ) ⟶
    SSet.uliftFunctor.{u+1}.obj (nerve J) where
  app _ x := ULift.up (x.down ⋙ sequence J)
  naturality _ _ _ := rfl

section Lifted
variable {J' : Type u} [SmallCategory J'] [IsFiltered J'] [CountableCategory J']
variable (j : J')

def forget : SSet.uliftFunctor.{u+1}.obj (actual j (sequence J')) ⟶
    SSet.uliftFunctor.{u+1}.obj (nerve ℕ) where
  app _ x := ULift.up x.down.x
  naturality := by
    intro r t g
    funext x
    exact ULift.ext _ _ (source (n:=r.unop.len) (m:=t.unop.len) g.unop x.down)

/-- The deleted face actually evaluates the restricted coherent diagram,
for every simplex, including composite arrows. -/
theorem evaluates {Z : SSet.{u+1}}
    (d : SSet.uliftFunctor.{u+1}.obj (nerve J') ⟶ Z)
    (x : Flag j (sequence J') n) :
    (forget j ≫ inclusion J' ≫ d).app (op ⦋n⦌) (ULift.up x) =
      d.app _ (ULift.up ((nerve J').δ 0 x.y)) := by
  exact congrArg (fun y => d.app (op ⦋n⦌) (ULift.up y)) x.back.symm

end Lifted
end Slice
namespace Parallel

/-- A one-object filtered category with composition given by maximum.
Every finite family is equalized. No transition kills all parallel pairs. -/
inductive Peak where
  | star

open Peak

instance cat : SmallCategory Peak where
  Hom _ _ := ℕ
  id _ := 0
  comp a b := max a b
  id_comp _ := Nat.zero_max _
  comp_id _ := Nat.max_zero _
  assoc _ _ _ := Nat.max_assoc _ _ _

instance count : CountableCategory Peak where
  countableObj := Function.Injective.countable (f:=fun _ : Peak => (0 : ℕ))
    (by intro x y _; cases x; cases y; rfl)
  countableHom _ _ := inferInstanceAs (Countable ℕ)

instance directed : IsFiltered Peak where
  nonempty := ⟨star⟩
  cocone_objs _ _ := ⟨star,(0 : ℕ),(0 : ℕ),trivial⟩
  cocone_maps _ y f g := by
    refine ⟨y,Nat.max f g,?_⟩
    have t (a b : ℕ) : max a (max a b) = max b (max a b) :=
      (max_eq_right (le_max_left a b)).trans (max_eq_right (le_max_right a b)).symm
    exact t f g

abbrev arrow (m : ℕ) (r : ℕ) : star ⟶ (sequence Peak).obj m := r

theorem separates (m : ℕ) : arrow m 0 ≠ arrow m 1 := Nat.zero_ne_one

theorem delayed (m r : ℕ) :
    ∃ n, ∀ k ≥ n, ∃ u : m ⟶ k, arrow m 0 ≫ (sequence Peak).map u =
      arrow m r ≫ (sequence Peak).map u := by
  obtain ⟨n,h⟩ := eventually (onto Peak) (arrow m 0) (arrow m r)
  refine ⟨n,fun k b => ?_⟩
  obtain ⟨u,v,e⟩ := h k b
  exact ⟨u,e.trans (congrArg (fun t => arrow m r ≫ (sequence Peak).map t)
    (Subsingleton.elim _ _))⟩

theorem no_uniform {m k : ℕ} (u : m ⟶ k) :
    ∃ r, arrow m 0 ≫ (sequence Peak).map u ≠ arrow m r ≫ (sequence Peak).map u := by
  let t : ℕ := (sequence Peak).map u
  refine ⟨t+1,?_⟩
  change max 0 t ≠ max (t+1) t
  rw [Nat.zero_max,max_eq_left (Nat.le_succ _)]
  exact Nat.ne_of_lt (Nat.lt_succ_self _)

theorem nonconstant (m : ℕ) :
    Slice.vertex (StructuredArrow.mk (T:=sequence Peak) (Y:=m) (arrow m 0)) ≠
      Slice.vertex (StructuredArrow.mk (T:=sequence Peak) (Y:=m) (arrow m 1)) := by
  intro e
  have t := congrArg (fun q : Slice.Flag star (sequence Peak) 0 =>
    (q.y.map' 0 1 : ℕ)) e
  exact Nat.zero_ne_one t

abbrev point (m r : ℕ) : Fiber star (sequence Peak) :=
  StructuredArrow.mk (T:=sequence Peak) (Y:=m) (arrow m r)

/-- Two distinct comma vertices become connected through a common
upper vertex. The two lifts use the very same ordinal edge. -/
theorem fork (m : ℕ) : ∃ x y : (Slice.actual star (sequence Peak)) _⦋1⦌,
    (Slice.actual star (sequence Peak)).δ 1 x = Slice.vertex (point m 0) ∧
    (Slice.actual star (sequence Peak)).δ 1 y = Slice.vertex (point m 1) ∧
    (Slice.actual star (sequence Peak)).δ 0 x = (Slice.actual star (sequence Peak)).δ 0 y ∧
    (x : Slice.Flag _ _ 1).x = (y : Slice.Flag _ _ 1).x ∧ x ≠ y := by
  obtain ⟨k,h⟩ := delayed m 1
  obtain ⟨u,e⟩ := h k le_rfl
  let z := StructuredArrow.mk (T:=sequence Peak) (Y:=k) (arrow m 0 ≫ (sequence Peak).map u)
  let f : point m 0 ⟶ z := StructuredArrow.homMk' _ u
  let g : point m 1 ⟶ z := StructuredArrow.homMk u e.symm
  let flag {a : Fiber star (sequence Peak)} (h : a ⟶ z) :=
    Slice.flags star (sequence Peak) 1 (ComposableArrows.mk₁ h)
  have atZero {a : Fiber star (sequence Peak)} (h : a ⟶ z) :
      (Slice.actual star (sequence Peak)).δ 1 (flag h) = Slice.vertex a := by
    change Slice.flags _ _ 0 ((space star (sequence Peak)).δ 1
      ((Slice.flags _ _ 1).symm (Slice.flags _ _ 1 _))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (Slice.flags _ _ 0) (ComposableArrows.ext₀ rfl)
  have atOne {a : Fiber star (sequence Peak)} (h : a ⟶ z) :
      (Slice.actual star (sequence Peak)).δ 0 (flag h) = Slice.vertex z := by
    change Slice.flags _ _ 0 ((space star (sequence Peak)).δ 0
      ((Slice.flags _ _ 1).symm (Slice.flags _ _ 1 _))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (Slice.flags _ _ 0) (ComposableArrows.ext₀ rfl)
  refine ⟨flag f,flag g,atZero f,atZero g,(atOne f).trans (atOne g).symm,?_,?_⟩
  · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  intro b
  exact nonconstant m ((atZero f).symm.trans
    ((congrArg ((Slice.actual star (sequence Peak)).δ 1) b).trans (atZero g)))

theorem regression (m : ℕ) :
    Contracts (StructuredArrow.mk (T:=sequence Peak) (Y:=m) (arrow m 1)) ∧
    (∃ k, ∃ u : m ⟶ k, arrow m 0 ≫ (sequence Peak).map u =
      arrow m 1 ≫ (sequence Peak).map u) ∧
    ∀ k, ∀ u : m ⟶ k, ∃ r, arrow m 0 ≫ (sequence Peak).map u ≠
      arrow m r ≫ (sequence Peak).map u := by
  obtain ⟨k,h⟩ := delayed m 1
  exact ⟨(comma Peak star).2 _,⟨k,h k le_rfl⟩,fun _ u => no_uniform u⟩

end Parallel

end GLCFoundations.Ladder
