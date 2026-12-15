import GLCCoherentCorner

/-!
# Reading path flags from an inner horn

A flag belongs to a retained face if all its paths omit the corresponding
vertex. Evaluate the horn on an endomorphism of the ordinal fixing the
flag and missing that vertex. Two such evaluations agree by naturality
after retracting onto their common fixed points.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
open scoped Classical
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.CoherentNerve.Assembly
open Corner

abbrev W (n : ℕ) := V.{u} (n+2)
abbrev lo (n : ℕ) := first.{u} (n+2)
abbrev hi (n : ℕ) := last.{u} (n+2)

variable {C : Type v} [Category.{u} C] [SimplicialCategory C] {n : ℕ}

/-- An actual inner horn with its distinguished interior vertex. -/
structure Horn (C : Type v) [Category.{u} C] [SimplicialCategory C] (n : ℕ) where
  k : interior.{u} (n+2)
  a : (Λ[n+2, k.val.down] : SSet) ⟶ SimplicialNerve C

theorem retract {J : Type u} [LinearOrder J] [Finite J] (S : Set J) (hne : S.Nonempty) :
    ∃ θ : J →o J, (∀ i, θ i ∈ S) ∧ ∀ i ∈ S, θ i = i := by
  obtain ⟨b,hb,minb⟩ := Set.Finite.exists_minimal_wrt id S (Set.toFinite S) hne
  have bot (i) (h : i ∈ S) : b ≤ i :=
    (le_total b i).elim id (fun e => (show b = i from minb i h e).le)
  have pick (i : J) : ∃ t ∈ S, (t ≤ i ∨ t = b) ∧ ∀ j ∈ S, j ≤ i → j ≤ t := by
    let T := {j ∈ S | j ≤ i}
    by_cases h : T.Nonempty
    · obtain ⟨t,⟨ht,ht'⟩,hm⟩ := Set.Finite.exists_maximal_wrt id T (Set.toFinite T) h
      exact ⟨t,ht,.inl ht',fun j hj e => (le_total j t).elim id
        (fun w => (show t = j from hm j ⟨hj,e⟩ w).ge)⟩
    · exact ⟨b,hb,.inr rfl,fun j hj e => (h ⟨j,hj,e⟩).elim⟩
  choose f hf using pick
  have mono : Monotone f := by
    intro i j h
    rcases (hf i).2.1 with h'|h'
    · exact (hf j).2.2 _ (hf i).1 (h'.trans h)
    · exact h'.le.trans (bot _ (hf j).1)
  refine ⟨⟨f,mono⟩,fun i => (hf i).1,fun i h => ?_⟩
  exact le_antisymm ((hf i).2.1.elim id (fun e => e.le.trans (bot i h))) ((hf i).2.2 i h le_rfl)

variable {x y z : W.{u} n} {m : SimplexCategoryᵒᵖ}

def Fixes (φ : W.{u} n →o W n) (a : (paths x y).obj m) : Prop :=
  ∀ l, ∀ i ∈ (a.obj l).I, φ i = i

theorem Fixes.left {φ : W.{u} n →o W n} {a : (paths x y).obj m} (h : Fixes φ a) :
    φ x = x := h 0 _ (a.obj 0).left

theorem Fixes.right {φ : W.{u} n →o W n} {a : (paths x y).obj m} (h : Fixes φ a) :
    φ y = y := h 0 _ (a.obj 0).right

private theorem flag_heq {x' y' : W.{u} n} (a : (paths x y).obj m) (b : (paths x' y').obj m)
    (hx : x = x') (hy : y = y') (h : ∀ l, (a.obj l).I = (b.obj l).I) : HEq a b := by
  subst x' y'
  apply heq_of_eq
  exact CategoryTheory.Functor.ext (fun l => SimplicialThickening.Path.ext (h l))
    (fun _ _ _ => Subsingleton.elim _ _)

theorem Fixes.flag {φ : W.{u} n →o W n} {a : (paths x y).obj m} (h : Fixes φ a) :
    HEq (((SimplicialThickening.functor φ).map (pt x) (pt y)).app m a) a := by
  refine flag_heq (x := φ x) (y := φ y) _ _ h.left h.right ?_
  intro l
  apply Set.ext
  intro i
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (h l j hj).symm ▸ hj
  · intro hi
    exact ⟨i,hi,h l i hi⟩

namespace Horn
variable (P : Horn C n)

def Valid (φ : W.{u} n →o W n) : Prop :=
  ∃ i, i ≠ P.k.val ∧ ∀ j, φ j ≠ i

private def simplex (φ : W.{u} n →o W n) : ⦋n+2⦌ ⟶ ⦋n+2⦌ :=
  SimplexCategory.Hom.mk {
    toFun i := (φ (ULift.up i)).down
    monotone' := fun _ _ h => φ.monotone h }

private def input (φ : W.{u} n →o W n) (h : P.Valid φ) :
    (Λ[n+2,P.k.val.down] : SSet.{max u v}) _⦋n+2⦌ := by
  refine ⟨SSet.stdSimplex.objEquiv.symm (simplex φ), ?_⟩
  obtain ⟨i,hi,hn⟩ := h
  intro e
  have mem := Set.eq_univ_iff_forall.mp e i.down
  rcases mem with ⟨j,hj⟩|hj
  · exact hn (ULift.up j) (ULift.ext _ _ hj)
  · exact hi (ULift.ext _ _ hj)

def eval (φ : W.{u} n →o W n) (h : P.Valid φ) : (SimplicialNerve C) _⦋n+2⦌ :=
  P.a.app _ (P.input φ h)

theorem eval_restrict {φ θ : W.{u} n →o W n} (h : P.Valid φ)
    (ht : P.Valid θ) (he : ∀ i, φ (θ i) = θ i) :
    (SimplicialNerve C).map (simplex θ).op (P.eval φ h) = P.eval θ ht := by
  have hw : (Λ[n+2,P.k.val.down] : SSet.{max u v}).map (simplex θ).op (P.input φ h) =
      P.input θ ht := by
    apply Subtype.ext
    change SSet.stdSimplex.objEquiv.symm (simplex θ ≫ simplex φ) =
      SSet.stdSimplex.objEquiv.symm (simplex θ)
    congr 1
    ext i : 3
    exact congrArg ULift.down (he (ULift.up i))
  exact (congrFun (P.a.naturality (simplex θ).op) (P.input φ h)).symm.trans
    (congrArg (P.a.app _) hw)

private theorem const_valid (x : W.{u} n) : P.Valid (OrderHom.const _ x) := by
  by_cases h : x = lo n
  · refine ⟨hi n,P.k.property.2.ne',fun _ => ?_⟩
    change x ≠ hi n
    rw [h]
    exact (P.k.property.1.trans P.k.property.2).ne
  · exact ⟨lo n,P.k.property.1.ne,fun _ => h⟩

/-- Evaluate the horn on a constant ordinal map to obtain its object at x. -/
def obj (x : W.{u} n) : C :=
  (P.eval _ (P.const_valid x)).obj (pt x)

theorem eval_obj {φ : W.{u} n →o W n} (h : P.Valid φ) (hx : φ x = x) :
    (P.eval φ h).obj (pt x) = P.obj x :=
  congrArg (fun t => t.obj (pt x)) (P.eval_restrict h (P.const_valid x) (fun _ => hx))

private theorem eval_input {φ θ : W.{u} n →o W n} (h : P.Valid φ) (ht : P.Valid θ)
    (he : ∀ i, φ (θ i) = θ i) (a : (paths x y).obj m) (ha : Fixes θ a) :
    HEq (((P.eval φ h).map (pt x) (pt y)).app m a)
      (((P.eval θ ht).map (pt x) (pt y)).app m a) := by
  rw [← P.eval_restrict h ht he]
  have aux {i j : W.{u} n} (b : (paths i j).obj m) (hi : i = x) (hj : j = y)
      (hab : HEq b a) : HEq (((P.eval φ h).map (pt x) (pt y)).app m a)
        (((P.eval φ h).map (pt i) (pt j)).app m b) := by
    subst i j
    cases eq_of_heq hab
    rfl
  exact aux (i := θ x) (j := θ y) _ ha.left ha.right ha.flag

/-- The value of a flag is independent of the retained face used to read it. -/
theorem overlap {φ ψ : W.{u} n →o W n} (h : P.Valid φ) (h' : P.Valid ψ)
    (a : (paths x y).obj m) (ha : Fixes φ a) (hb : Fixes ψ a) :
    HEq (((P.eval φ h).map (pt x) (pt y)).app m a)
      (((P.eval ψ h').map (pt x) (pt y)).app m a) := by
  let S := {i | φ i = i ∧ ψ i = i}
  obtain ⟨θ,hθ,hfix⟩ := retract S ⟨x,ha.left,hb.left⟩
  have ht : P.Valid θ := by
    obtain ⟨i,hi,hn⟩ := h
    exact ⟨i,hi,fun j e => hn (θ j) ((hθ j).1.trans e)⟩
  have hf : Fixes θ a := fun l i hi => hfix i ⟨ha l i hi,hb l i hi⟩
  exact (P.eval_input h ht (fun i => (hθ i).1) a hf).trans
    (P.eval_input h' ht (fun i => (hθ i).2) a hf).symm

def Known (a : (paths x y).obj m) : Prop :=
  ∃ φ, P.Valid φ ∧ Fixes φ a

theorem known_iff (a : (paths x y).obj m) :
    P.Known a ↔ ∃ j, j ≠ P.k.val ∧ ∀ l, j ∉ (a.obj l).I := by
  constructor
  · rintro ⟨φ,⟨j,hj,hn⟩,hf⟩
    exact ⟨j,hj,fun l h => hn j (hf l j h)⟩
  · rintro ⟨j,hj,hn⟩
    obtain ⟨φ,hφ,he⟩ := retract {i | i ≠ j} ⟨x,fun e => hn 0 (e ▸ (a.obj 0).left)⟩
    exact ⟨φ,⟨j,hj,hφ⟩,fun l i h => he i (fun e => hn l (e ▸ h))⟩

abbrev target (x y : W.{u} n) := sHom (P.obj x) (P.obj y)

private theorem value (a : (paths x y).obj m) (h : P.Known a) :
    ∃ w : (P.target x y).obj m, ∀ (φ) (hv : P.Valid φ), Fixes φ a →
      HEq w (((P.eval φ hv).map (pt x) (pt y)).app m a) := by
  obtain ⟨ψ,hψ,hb⟩ := h
  have aux (X Y : C) (hx : X = P.obj x) (hy : Y = P.obj y) (b : (sHom X Y).obj m) :
      ∃ w : (P.target x y).obj m, HEq w b := by
    subst X Y
    exact ⟨b,HEq.rfl⟩
  obtain ⟨w,hw⟩ := aux _ _ (P.eval_obj hψ hb.left) (P.eval_obj hψ hb.right)
    (((P.eval ψ hψ).map (pt x) (pt y)).app m a)
  exact ⟨w,fun φ hv ha => hw.trans (P.overlap hψ hv a hb ha)⟩

def read (a : (paths x y).obj m) (h : P.Known a) : (P.target x y).obj m :=
  (P.value a h).choose

theorem read_eval (a : (paths x y).obj m) (h : P.Known a)
    {φ} (hv : P.Valid φ) (hf : Fixes φ a) :
    HEq (P.read a h) (((P.eval φ hv).map (pt x) (pt y)).app m a) :=
  (P.value a h).choose_spec φ hv hf

theorem read_map {l : SimplexCategoryᵒᵖ} (θ : m ⟶ l) (a : (paths x y).obj m)
    (h : P.Known a) (h' : P.Known ((paths x y).map θ a)) :
    P.read _ h' = (P.target x y).map θ (P.read a h) := by
  obtain ⟨φ,hv,hf⟩ := h
  have hf' : Fixes φ ((paths x y).map θ a) := fun i => hf (θ.unop.toOrderHom i)
  have aux (X Y : C) (hx : X = P.obj x) (hy : Y = P.obj y)
      (b : (sHom X Y).obj m) (w : (P.target x y).obj m) (hw : HEq w b) :
      HEq ((sHom X Y).map θ b) ((P.target x y).map θ w) := by
    subst X Y
    cases eq_of_heq hw
    rfl
  exact eq_of_heq ((P.read_eval _ h' hv hf').trans
    ((heq_of_eq (congrFun (((P.eval φ hv).map (pt x) (pt y)).naturality θ) a)).trans
      (aux _ _ (P.eval_obj hv hf.left) (P.eval_obj hv hf.right) _ _
        (P.read_eval a ⟨φ,hv,hf⟩ hv hf))))

/-- Every interval except the entire ordinal misses an outer vertex. -/
def Proper (x y : W.{u} n) : Prop := x ≠ lo n ∨ y ≠ hi n

theorem known_of_proper (h : Proper x y) (a : (paths x y).obj m) : P.Known a := by
  apply (P.known_iff a).mpr
  rcases h with hx|hy
  · refine ⟨lo n,P.k.property.1.ne,fun i e => hx ?_⟩
    exact le_antisymm ((a.obj i).left_le _ e) (show 0 ≤ x.down from Fin.zero_le _)
  · refine ⟨hi n,P.k.property.2.ne',fun i e => hy ?_⟩
    exact le_antisymm (show y.down ≤ Fin.last _ from Fin.le_last _) ((a.obj i).le_right _ e)

/-- The simplicial Hom map on a proper interval, extracted from the horn. -/
def short (h : Proper x y) : paths x y ⟶ P.target x y where
  app _ a := P.read a (P.known_of_proper h a)
  naturality _ _ θ := by
    funext a
    exact P.read_map θ a (P.known_of_proper h a) (P.known_of_proper h _)

abbrev union (a : (paths x y).obj m) (b : (paths y z).obj m) : (paths x z).obj m :=
  (sHomComp (pt x) (pt y) (pt z)).app m (a,b)

abbrev mul (a : (P.target x y).obj m) (b : (P.target y z).obj m) : (P.target x z).obj m :=
  (sHomComp (P.obj x) (P.obj y) (P.obj z)).app m (a,b)

theorem read_comp (a : (paths x y).obj m) (b : (paths y z).obj m)
    (ha : P.Known a) (hb : P.Known b) (h : P.Known (union a b)) :
    P.read _ h = P.mul (P.read a ha) (P.read b hb) := by
  obtain ⟨φ,hv,hf⟩ := h
  have hf₁ : Fixes φ a := fun l i hi => hf l i (Or.inl hi)
  have hf₂ : Fixes φ b := fun l i hi => hf l i (Or.inr hi)
  have aux (X Y Z : C) (hx : X = P.obj x) (hy : Y = P.obj y) (hz : Z = P.obj z)
      (u : (sHom X Y).obj m) (v : (sHom Y Z).obj m)
      (hu : HEq (P.read a ha) u) (hw : HEq (P.read b hb) v) :
      HEq ((sHomComp X Y Z).app m (u,v)) (P.mul (P.read a ha) (P.read b hb)) := by
    subst X Y Z
    cases eq_of_heq hu
    cases eq_of_heq hw
    rfl
  refine eq_of_heq ((P.read_eval _ ⟨φ,hv,hf⟩ hv hf).trans ?_)
  have hc := congrFun (NatTrans.congr_app ((P.eval φ hv).map_comp (pt x) (pt y) (pt z)) m) (a,b)
  exact (heq_of_eq hc).trans (aux _ _ _ (P.eval_obj hv hf₁.left) (P.eval_obj hv hf₂.left)
    (P.eval_obj hv hf₂.right) _ _ (P.read_eval _ ha hv hf₁) (P.read_eval _ hb hv hf₂))

theorem short_id (h : Proper x x) :
    eId SSet (pt x) ≫ P.short h = eId SSet (P.obj x) := by
  apply NatTrans.ext
  funext m w
  let a := (eId SSet (pt x)).app m w
  have hf : Fixes (OrderHom.const _ x) a := fun _ _ e => (show _ = x from e).symm
  have aux (X : C) (hx : X = P.obj x) :
      HEq ((eId SSet X).app m w) ((eId SSet (P.obj x)).app m w) := by
    subst X
    rfl
  refine eq_of_heq ((P.read_eval a (P.known_of_proper h a) (P.const_valid x) hf).trans ?_)
  exact (heq_of_eq (congrFun (NatTrans.congr_app ((P.eval _ (P.const_valid x)).map_id (pt x)) m)
    w)).trans (aux _ (P.eval_obj (P.const_valid x) hf.left))

/-- A retraction onto a retained face gives that face back upon
restriction along its coface. -/
theorem eval_face (j : Fin (n+3)) (hj : j ≠ P.k.val.down)
    {φ} (h : P.Valid φ) (hf : ∀ i, i ≠ ULift.up j → φ i = i) :
    (SimplicialNerve C).δ j (P.eval φ h) =
      P.a.app _ (SSet.horn.face P.k.val.down j hj) := by
  have hw : (Λ[n+2,P.k.val.down] : SSet.{max u v}).map (SimplexCategory.δ j).op (P.input φ h) =
      SSet.horn.face P.k.val.down j hj := by
    apply Subtype.ext
    change SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j ≫ simplex φ) = _
    have hv : (SSet.horn.face.{max u v} P.k.val.down j hj).val =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) :=
      SSet.stdSimplex.yonedaEquiv_map (SimplexCategory.δ j)
    rw [hv]
    congr 1
    ext i : 3
    exact congrArg ULift.down (hf (ULift.up (j.succAbove i))
      (fun e => Fin.succAbove_ne j i (congrArg ULift.down e)))
  exact (congrFun (P.a.naturality (SimplexCategory.δ j).op) (P.input φ h)).symm.trans
    (congrArg (P.a.app _) hw)

end Horn
end GLCFoundations.CoherentNerve.Assembly
