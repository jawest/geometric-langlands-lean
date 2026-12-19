import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Data.Countable.Basic
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Ladder
open scoped Classical

variable (J : Type u) [Category.{v} J]
abbrev ArrowCode := Σ a b : J, (a ⟶ b)
variable {J}
abbrev tag {i j : J} (f : i ⟶ j) : ArrowCode J := ⟨i,j,f⟩

namespace Window

variable (w : Finset (ArrowCode J))

def nodes : Finset J := w.image Sigma.fst ∪ w.image (fun f => f.2.1)

theorem src {i j : J} {f : i ⟶ j} (h : tag f ∈ w) : i ∈ nodes w :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,rfl⟩)

theorem dst {i j : J} {f : i ⟶ j} (h : tag f ∈ w) : j ∈ nodes w :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,rfl⟩)

def entries (e : {x // x ∈ w}) :
    Σ' (i j : J) (_ : i ∈ nodes w) (_ : j ∈ nodes w), i ⟶ j :=
  ⟨e.val.1,e.val.2.1,src w (f:=e.val.2.2) e.property,
    dst w (f:=e.val.2.2) e.property,e.val.2.2⟩

abbrev edges := (Set.finite_range (entries w)).toFinset

variable [IsFiltered J]

abbrev tip := IsFiltered.sup (nodes w) (edges w)

abbrev leg {i : J} (a : i ∈ nodes w) : i ⟶ tip w :=
  IsFiltered.toSup _ _ a

theorem commute {i j : J} (f : i ⟶ j) (h : tag f ∈ w) :
    f ≫ leg w (dst w h) = leg w (src w h) :=
  IsFiltered.toSup_commutes _ _ _ _ ((Set.Finite.mem_toFinset _).mpr ⟨⟨tag f,h⟩,rfl⟩)

def outgoing (i : {x // x ∈ nodes w}) := tag (leg w i.property)

/-- Keep the actual legs of the previous window so that the next
choice of cocone commutes with them, even for parallel morphisms. -/
def grow (e : ArrowCode J) : Finset (ArrowCode J) :=
  insert e (insert (tag (𝟙 (tip w))) (w ∪ (Set.finite_range (outgoing w)).toFinset))

theorem retain (e : ArrowCode J) : w ⊆ grow w e :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))

theorem apex (e) : tip w ∈ nodes (grow w e) :=
  src _ (f:=𝟙 (tip w)) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem keep (e) {i : J} (a : i ∈ nodes w) : tag (leg w a) ∈ grow w e :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
    ((Set.Finite.mem_toFinset _).mpr ⟨⟨i,a⟩,rfl⟩)))

end Window

open Window
variable [IsFiltered J] (a : ℕ → ArrowCode J)

def stage : ℕ → Finset (ArrowCode J)
  | 0 => ∅
  | n+1 => grow (stage n) (a n)

theorem nested : Monotone (stage a) :=
  monotone_nat_of_le_succ fun _ => retain _ _

abbrev obj (n) := tip (stage a n)
def step (n) : obj a n ⟶ obj a (n+1) :=
  leg _ (apex _ (a n))

abbrev ray : ℕ ⥤ J := Functor.ofSequence (X:=obj a) (step a)

theorem remembers {i : J} {m n : ℕ} (h : i ∈ nodes (stage a m)) (p : m ≤ n) :
    ∃ b : i ∈ nodes (stage a n),
      leg _ h ≫ (ray a).map (homOfLE p) = leg _ b := by
  induction n, p using Nat.le_induction with
  | base =>
    refine ⟨h,?_⟩
    rw [show homOfLE (le_refl m) = 𝟙 m from rfl,CategoryTheory.Functor.map_id]
    exact comp_id _
  | succ n hn ih =>
    obtain ⟨b,e⟩ := ih
    have t := keep (stage a n) (a n) b
    refine ⟨src _ t,?_⟩
    rw [show homOfLE (Nat.le.step hn) = homOfLE hn ≫ homOfLE (Nat.le_succ n) from rfl,
      Functor.map_comp,← assoc,e]
    unfold ray
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact commute _ _ t

theorem lands {i : J} {m n : ℕ} (f : i ⟶ (ray a).obj m)
    (h : tag f ∈ stage a n) (p : m < n) :
    f ≫ (ray a).map (homOfLE p.le) = leg _ (src _ h) := by
  have e : (ray a).map (homOfLE (Nat.le_succ m)) = step a m :=
    Functor.ofSequence_map_homOfLE_succ _ _
  obtain ⟨b,t⟩ := remembers a (m:=m+1) (apex (stage a m) (a m)) (show m+1 ≤ n from p)
  rw [show homOfLE p.le = homOfLE (Nat.le_succ m) ≫ homOfLE (show m+1 ≤ n from p) from rfl,
    Functor.map_comp,e]
  change f ≫ leg _ _ ≫ _ = _
  rw [t]
  exact commute _ _ h

variable {a}

theorem hits (s : Function.Surjective a) (e : ArrowCode J) :
    ∃ m, ∀ n ≥ m, e ∈ stage a n := by
  obtain ⟨i,rfl⟩ := s e
  exact ⟨i+1,fun _ h => nested a h (Finset.mem_insert_self _ _)⟩

/-- Arrows into different stages agree throughout a common tail. -/
theorem eventually (s : Function.Surjective a) {i : J} {m n : ℕ}
    (f : i ⟶ (ray a).obj m) (g : i ⟶ (ray a).obj n) :
    ∃ r, ∀ k ≥ r, ∃ (u : m ⟶ k) (v : n ⟶ k),
      f ≫ (ray a).map u = g ≫ (ray a).map v := by
  obtain ⟨l,hl⟩ := hits s (tag f)
  obtain ⟨p,hp⟩ := hits s (tag g)
  refine ⟨max (max l p) (max m n + 1),fun k hk => ?_⟩
  have x := lands a f (hl k (by omega)) (by omega)
  have y := lands a g (hp k (by omega)) (by omega)
  exact ⟨_,_,x.trans y.symm⟩

theorem filtered (s : Function.Surjective a) (i : J) :
    IsFiltered (StructuredArrow i (ray a)) where
  nonempty := by
    obtain ⟨m,h⟩ := hits s (tag (𝟙 i))
    exact ⟨StructuredArrow.mk (T:=ray a) (Y:=m) (leg _ (src _ (h m le_rfl)))⟩
  cocone_objs x y := by
    obtain ⟨k,h⟩ := eventually s x.hom y.hom
    obtain ⟨u,v,e⟩ := h k le_rfl
    exact ⟨_,StructuredArrow.homMk' x u,StructuredArrow.homMk v e.symm,trivial⟩
  cocone_maps _ _ f g := ⟨_,𝟙 _,by rw [StructuredArrow.hom_ext f g (Subsingleton.elim _ _)]⟩

variable (J) [CountableCategory J]
def listing : ℕ → ArrowCode J := by
  let i : J := Classical.choice IsFiltered.nonempty
  letI : Nonempty (ArrowCode J) := ⟨tag (𝟙 i)⟩
  exact (exists_surjective_nat (ArrowCode J)).choose

theorem onto : Function.Surjective (listing J) := by
  let i : J := Classical.choice IsFiltered.nonempty
  letI : Nonempty (ArrowCode J) := ⟨tag (𝟙 i)⟩
  exact (exists_surjective_nat (ArrowCode J)).choose_spec

abbrev sequence : ℕ ⥤ J := ray (listing J)

theorem final : (sequence J).Final where
  out i := by
    letI := filtered (onto J) i
    exact IsFiltered.isConnected _

/-- Lifting finite diagrams in each comma, including diagrams with relations. -/
theorem finite_lift (i : J) {K : Type*} [SmallCategory K] [FinCategory K]
    (D : K ⥤ StructuredArrow i (sequence J)) : Nonempty (Cocone D) := by
  letI := filtered (onto J) i
  exact IsFiltered.cocone_nonempty _

section Dual
open Opposite
variable (B : Type u) [Category.{v} B] [IsCofiltered B] [CountableCategory B]

/-- Dual form of the countable sequence construction. -/
theorem initial : ∃ F : ℕᵒᵖ ⥤ B, F.Initial := by
  letI : Countable Bᵒᵖ := Function.Injective.countable (f:=fun x : Bᵒᵖ => unop x)
    (fun _ _ e => congrArg op e)
  letI : CountableCategory Bᵒᵖ := {
    countableHom := fun i j => Function.Injective.countable (f:=fun f : i ⟶ j => f.unop)
      (fun _ _ e => congrArg Quiver.Hom.op e) }
  letI := final Bᵒᵖ
  exact ⟨(sequence Bᵒᵖ).op ⋙ (opOpEquivalence B).functor,inferInstance⟩

theorem countable_limits (C : Type*) [Category C] [HasLimitsOfShape ℕᵒᵖ C] :
    HasLimitsOfShape B C := by
  obtain ⟨F,h⟩ := initial B
  exact CategoryTheory.Functor.Initial.hasLimitsOfShape_of_initial F

end Dual

section Contraction
variable {B : Type u} [Category.{v} B] {F : ℕ ⥤ B} {i : B}

abbrev Fiber (i : B) (F : ℕ ⥤ B) := StructuredArrow i F

theorem thin {x y : Fiber i F} (f g : x ⟶ y) : f = g :=
  StructuredArrow.hom_ext f g (Subsingleton.elim _ _)

/-- Two arrows out of the same comma object are comparable by their heights. -/
def connect {z x y : Fiber i F} (f : z ⟶ x) (g : z ⟶ y) (h : x.right ≤ y.right) :
    x ⟶ y :=
  StructuredArrow.homMk (homOfLE h) (by
    rw [← StructuredArrow.w f,assoc,← F.map_comp,
      show f.right ≫ homOfLE h = g.right from Subsingleton.elim _ _]
    exact StructuredArrow.w g)

variable [IsFiltered (Fiber i F)] (z : Fiber i F)

def together (x : Fiber i F) (n : ℕ) :=
  ∃ t : Fiber i F, t.right = n ∧ Nonempty (x ⟶ t) ∧ Nonempty (z ⟶ t)

theorem bound (x : Fiber i F) : ∃ n, together z x n := by
  obtain ⟨t,f,g,_⟩ := IsFilteredOrEmpty.cocone_objs x z
  exact ⟨t.right,t,rfl,⟨f⟩,⟨g⟩⟩

abbrev upper (x : Fiber i F) := (Nat.find_spec (bound z x)).choose

def left (x : Fiber i F) : x ⟶ upper z x :=
  (Nat.find_spec (bound z x)).choose_spec.2.1.some

def right (x : Fiber i F) : z ⟶ upper z x :=
  (Nat.find_spec (bound z x)).choose_spec.2.2.some

theorem least (x y : Fiber i F) (f : x ⟶ y) (g : z ⟶ y) :
    (upper z x).right ≤ y.right := by
  refine le_trans (Nat.find_spec (bound z x)).choose_spec.1.le ?_
  exact Nat.find_min' (bound z x) ⟨y,rfl,⟨f⟩,⟨g⟩⟩

/-- The least common height above z and x is functorial even though
an arbitrary choice of filtered bounds need not be. -/
def raise : Fiber i F ⥤ Fiber i F where
  obj := upper z
  map {x y} f := connect (right z x) (right z y)
    (least z x _ (f ≫ left z y) (right z y))
  map_id _ := thin _ _
  map_comp _ _ := thin _ _

def fromId : 𝟭 (Fiber i F) ⟶ raise z where
  app := left z
  naturality _ _ _ := thin _ _

def fromPoint : (CategoryTheory.Functor.const _).obj z ⟶ raise z where
  app := right z
  naturality _ _ _ := thin _ _

end Contraction

open Simplicial Opposite MonoidalCategory

abbrev interval : SSet.{u} := SSet.stdSimplex.obj ⦋1⦌

def endAt (X : SSet.{u}) (j : Fin 2) : X ⟶ X ⊗ interval where
  app t x := (x,SSet.stdSimplex.const 1 j t)
  naturality _ _ _ := rfl

section Nerve
variable {B : Type u} [Category.{v} B] {F : ℕ ⥤ B} {i : B}
variable {U V : Fiber i F ⥤ Fiber i F} (p : U ⟶ V)
variable {n : ℕ}

def pick (U V : Fiber i F ⥤ Fiber i F) (x : Fiber i F) (j : Fin 2) :=
  if j = 0 then U.obj x else V.obj x

theorem moves {x y : Fiber i F} (f : x ⟶ y) {j k : Fin 2} (h : j ≤ k)
    (α : U ⟶ V) : Nonempty (pick U V x j ⟶ pick U V y k) := by
  unfold pick
  split
  · split
    · exact ⟨U.map f⟩
    exact ⟨α.app x ≫ V.map f⟩
  next e =>
    rw [if_neg (fun b => e (le_antisymm (h.trans b.le) (Fin.zero_le _)))]
    exact ⟨V.map f⟩

def mix (x : ComposableArrows (Fiber i F) n) (t : interval.{v} _⦋n⦌) :
    ComposableArrows (Fiber i F) n where
  obj j := pick U V (x.obj j) (t.down.toOrderHom j)
  map f := (moves (x.map f) (t.down.toOrderHom.monotone (leOfHom f)) p).some
  map_id _ := thin _ _
  map_comp _ _ := thin _ _

abbrev space (i : B) (F : ℕ ⥤ B) := nerve (Fiber i F)

def prism : space i F ⊗ interval ⟶ space i F where
  app t x := mix p (n:=t.unop.len) x.1 x.2
  naturality _ _ _ := rfl

theorem prism_zero : endAt _ 0 ≫ prism p = nerveMap U := by
  apply NatTrans.ext
  funext t x
  exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin _ _)

theorem prism_one : endAt _ 1 ≫ prism p = nerveMap V := by
  apply NatTrans.ext
  funext t x
  exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin _ _)

variable (z : Fiber i F)

abbrev fixed : space i F ⟶ space i F :=
  SSet.const ((nerveEquiv _).symm z)

theorem const_map :
    nerveMap ((CategoryTheory.Functor.const (Fiber i F)).obj z) = fixed z := by
  apply NatTrans.ext
  funext t x
  exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin _ _)

theorem identity : nerveMap (𝟭 (Fiber i F)) = 𝟙 (space i F) := rfl

variable [IsFiltered (Fiber i F)]

theorem fixed_vertex : (raise z).obj z = z := by
  have e : (upper z z).right = z.right :=
    le_antisymm (least z z z (𝟙 z) (𝟙 z)) (leOfHom (left z z).right)
  have d : ∀ (x y : Fiber i F) (_ : x ⟶ y), y.right = x.right → y = x := by
    intro x y f h
    obtain ⟨a,g,rfl⟩ := StructuredArrow.mk_surjective x
    obtain ⟨b,k,rfl⟩ := StructuredArrow.mk_surjective y
    change b = a at h
    subst b
    have l : g ≫ F.map (𝟙 a) = k :=
      (congrArg (fun t => g ≫ F.map t) (show 𝟙 a = f.right from Subsingleton.elim _ _)).trans
        (StructuredArrow.w f)
    rw [F.map_id,comp_id] at l
    subst k
    rfl
  exact d _ _ (left z z) e

end Nerve

section Based
variable {B : Type u} [Category.{v} B] {F : ℕ ⥤ B} {i : B}
variable {U V : Fiber i F ⥤ Fiber i F} (z : Fiber i F)

/-- Both times and all higher parameters stay fixed over the chosen point. -/
theorem relative (p : U ⟶ V) (a : U.obj z = z) (b : V.obj z = z) :
    (fixed z ▷ interval) ≫ prism p =
      (ChosenFiniteProducts.fst (space i F) interval) ≫ fixed z := by
  apply NatTrans.ext
  funext t x
  refine ComposableArrows.ext (fun j => ?_) (fun _ _ => thin _ _)
  change pick U V z _ = z
  unfold pick
  split <;> assumption

/-- A based contraction by a zigzag, with two forward simplicial homotopies.
No Kan hypothesis on the comma nerve is required. -/
def Contracts (z : Fiber i F) :=
  ∃ H K : space i F ⊗ interval ⟶ space i F,
    endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 0 ≫ K = fixed z ∧
    endAt _ 1 ≫ H = endAt _ 1 ≫ K ∧
    (fixed z ▷ interval) ≫ H = ChosenFiniteProducts.fst _ _ ≫ fixed z ∧
    (fixed z ▷ interval) ≫ K = ChosenFiniteProducts.fst _ _ ≫ fixed z

theorem based [IsFiltered (Fiber i F)] : Contracts z :=
  ⟨prism (fromId z),prism (fromPoint z),(prism_zero _).trans identity,
    (prism_zero _).trans (const_map z),(prism_one _).trans (prism_one _).symm,
    relative z _ rfl (fixed_vertex z),relative z _ rfl (fixed_vertex z)⟩

end Based

theorem comma (i : J) : Nonempty (Fiber i (sequence J)) ∧
    ∀ z : Fiber i (sequence J), Contracts z := by
  letI := filtered (onto J) i
  exact ⟨IsFiltered.nonempty,fun z => based z⟩

end GLCFoundations.Ladder
