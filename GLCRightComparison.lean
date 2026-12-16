import GLCRightAssembly
/-!
# The last-vertex comparison

Each path in a mixed interval has a greatest vertex before the tip.
On flags these vertices form a monotone sequence. Reading an enriched
simplex on that sequence gives a genuine right mapping simplex.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right
open Corner

variable {n m : ℕ} {i j : V.{u} n} {t : SimplexCategoryᵒᵖ}
private abbrev Path (i : V.{u} n) := pt (old i) ⟶ pt (endPt n)

private theorem greatest (p : Path i) :
    ∃ r : V.{u} n, old r ∈ p.I ∧ ∀ s : V.{u} n, old s ∈ p.I → s ≤ r := by
  let U := {s : V.{u} n | old s ∈ p.I}
  obtain ⟨r,hr,h⟩ := Set.Finite.exists_maximal_wrt id U (Set.toFinite U) ⟨i,p.left⟩
  exact ⟨r,hr,fun s hs => (le_total s r).elim id
    (fun e => (show r = s from h s hs e).ge)⟩

private def peak (p : Path i) := (greatest p).choose

private theorem peak_join (p : pt (old i) ⟶ pt (old j)) (q : Path j) :
    peak (p ≫ q) = peak q := by
  apply le_antisymm
  · rcases (greatest (p ≫ q)).choose_spec.1 with h|h
    · exact le_trans (show peak (p ≫ q) ≤ j from p.le_right _ h)
        ((greatest q).choose_spec.2 j q.left)
    exact (greatest q).choose_spec.2 _ h
  exact (greatest (p ≫ q)).choose_spec.2 _ (.inr (greatest q).choose_spec.1)

def cut (a : (leg i).obj t) : t.unop ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk {
    toFun r := (peak (a.obj r)).down
    monotone' := fun r s h => (greatest (a.obj s)).choose_spec.2 _
      ((a.map (homOfLE h)).1.1 (greatest (a.obj r)).choose_spec.1) }

theorem cut_mem (a : (leg i) _⦋m⦌) (r : V.{u} m) :
    old (act (cut a) r) ∈ (a.obj r.down).I := (greatest (a.obj r.down)).choose_spec.1

theorem le_cut (a : (leg i) _⦋m⦌) (r : V.{u} m) {x : V.{u} n}
    (h : old x ∈ (a.obj r.down).I) : x ≤ act (cut a) r :=
  (greatest (a.obj r.down)).choose_spec.2 x h

theorem cut_last_of_mem (a : (leg i).obj t) (r : Fin (t.unop.len+1))
    (h : old (last n) ∈ (a.obj r).I) : (cut a).toOrderHom r = Fin.last n :=
  le_antisymm (Fin.le_last _) ((greatest (a.obj r)).choose_spec.2 (last n) h)

theorem cut_join (a : (paths (old i) (old j)).obj t) (b : (leg j).obj t) :
    cut (join a b) = cut b := by
  ext r : 3
  exact congrArg ULift.down (peak_join (a.obj r) (b.obj r))

theorem cut_push (θ : ⦋n⦌ ⟶ ⦋m⦌) (a : (leg i).obj t) :
    cut ((push (act (extend θ)) (act_old θ i) (act_end θ)).app t a) = cut a ≫ θ := by
  let b := (push (act (extend θ)) (act_old θ i) (act_end θ)).app t a
  ext r : 3
  apply congrArg ULift.down (a₁ := peak (b.obj r)) (a₂ := act θ (peak (a.obj r)))
  apply le_antisymm
  · have h : old (peak (b.obj r)) ∈ (b.obj r).I := (greatest (b.obj r)).choose_spec.1
    dsimp only [b] at h
    rw [push_set] at h
    obtain ⟨x,hx,he⟩ := h
    obtain ⟨y,rfl⟩|rfl := casesPt x
    · rw [act_old] at he
      have e : act θ y = peak (b.obj r) := ULift.ext _ _ (Fin.castSucc_injective _
        (congrArg ULift.down he))
      rw [← e]
      exact (act θ).monotone ((greatest (a.obj r)).choose_spec.2 y hx)
    rw [act_end] at he
    exact (old_ne _ he.symm).elim
  apply (greatest (b.obj r)).choose_spec.2
  dsimp only [b]
  rw [push_set]
  exact ⟨_, (greatest (a.obj r)).choose_spec.1, act_old θ _⟩

variable {K L : SSet.{u}}

def embed (K : SSet.{u}) : K ⟶ flags K where
  app t x := {
    maps := fun i => {
      app _ a := K.map (cut a).op x
      naturality := by
        intro r s f
        funext a
        exact FunctorToTypes.map_comp_apply K (cut a).op f x }
    prepend := by
      intro i j t a b
      dsimp only
      rw [cut_join] }
  naturality := by
    intro r s θ
    funext x
    apply Family.ext
    funext i
    apply NatTrans.ext
    funext t a
    change K.map (cut a).op (K.map θ x) = K.map
      (cut ((push (act (extend (arr θ.unop))) (act_old (arr θ.unop) i)
        (act_end (arr θ.unop))).app t a)).op x
    rw [cut_push, op_comp, FunctorToTypes.map_comp_apply]
    rfl

theorem embed_natural (f : K ⟶ L) : f ≫ embed L = embed K ≫ flagsMap f := by
  apply NatTrans.ext
  funext t x
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext s a
  exact (congrFun (f.naturality (cut a).op) x).symm

/-- The growing flag 0…r followed by the tip. -/
def stairs (n : ℕ) : (leg (first.{u} n)) _⦋n⦌ where
  obj r := {
    I := {x | x ≤ old (ULift.up r) ∨ x = endPt n}
    left := Or.inl (Fin.zero_le _)
    right := Or.inr rfl
    left_le := fun x _ => Fin.zero_le x.down
    le_right := fun x _ => le_end x }
  map {i j} f := by
    refine ⟨⟨?_⟩⟩
    rintro x (h|h)
    · exact Or.inl (le_trans h (show old (ULift.up i) ≤ old (ULift.up j) from leOfHom f))
    exact Or.inr h
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem cut_stairs (n : ℕ) : cut (stairs.{u} n) = 𝟙 _ := by
  ext r : 3
  let p := (stairs.{u} n).obj r
  apply le_antisymm
  · exact ((greatest p).choose_spec.1).resolve_right (old_ne _)
  exact (greatest p).choose_spec.2 (ULift.up r) (.inl le_rfl)

theorem embed_injective (t : SimplexCategoryᵒᵖ) : Function.Injective ((embed K).app t) := by
  intro x y h
  have e := congrArg (fun a : Family K t.unop.len =>
    (a.maps (first _)).app t (stairs t.unop.len)) h
  change K.map (cut (stairs.{u} t.unop.len)).op x = K.map (cut (stairs.{u} t.unop.len)).op y at e
  rw [cut_stairs, op_id, CategoryTheory.Functor.map_id] at e
  exact e

def flagFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := flags
  map := flagsMap
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C : Type v} [Category.{u} C] [SimplicialCategory C] {X Y X' Y' : C}

/-- Direct comparison from the enriched Hom to the right mapping space. -/
def toRight (X Y : C) : SSet.uliftFunctor.{v}.obj (sHom X Y) ⟶ hom X Y :=
  SSet.uliftFunctor.map (embed _) ≫ (flagsIso X Y).inv

theorem toRight_injective (t : SimplexCategoryᵒᵖ) :
    Function.Injective ((toRight X Y).app t) := by
  intro x y h
  have e := congrArg (fun z => (flagsIso X Y).hom.app t z) h
  change ((toRight X Y ≫ (flagsIso X Y).hom).app t x) =
    ((toRight X Y ≫ (flagsIso X Y).hom).app t y) at e
  rw [toRight, Category.assoc, Iso.inv_hom_id, Category.comp_id] at e
  exact ULift.ext _ _ (embed_injective (K := sHom X Y) t (congrArg ULift.down e))

/-- Transport a map of enriched Hom spaces by applying it to every
mixed interval. This works for changes of both endpoints. -/
def changeHom (f : sHom X Y ⟶ sHom X' Y') : hom X Y ⟶ hom X' Y' :=
  (flagsIso X Y).hom ≫ SSet.uliftFunctor.map (flagsMap f) ≫ (flagsIso X' Y').inv

theorem changeHom_read (f : sHom X Y ⟶ sHom X' Y') :
    changeHom f ≫ comparison X' Y' = comparison X Y ≫ SSet.uliftFunctor.map (flagsMap f) := by
  change _ ≫ (flagsIso X' Y').hom = (flagsIso X Y).hom ≫ _
  rw [changeHom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem toRight_natural (f : sHom X Y ⟶ sHom X' Y') :
    SSet.uliftFunctor.{v}.map f ≫ toRight X' Y' = toRight X Y ≫ changeHom f := by
  rw [toRight, toRight, changeHom, Category.assoc, ← Category.assoc (flagsIso X Y).inv,
    Iso.inv_hom_id, Category.id_comp, ← Category.assoc, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, embed_natural]

/-- Contravariance in X and covariance in Y use Mathlib's enriched Hom bifunctor. -/
def whisker (a : X' ⟶ X) (b : Y ⟶ Y') : hom X Y ⟶ hom X' Y' :=
  changeHom (((sHomFunctor C).map a.op).app Y ≫ ((sHomFunctor C).obj (op X')).map b)

theorem toRight_whisker (a : X' ⟶ X) (b : Y ⟶ Y') :
    SSet.uliftFunctor.{v}.map (((sHomFunctor C).map a.op).app Y ≫
      ((sHomFunctor C).obj (op X')).map b) ≫ toRight X' Y' =
      toRight X Y ≫ whisker a b := toRight_natural _

end GLCFoundations.CoherentNerve.Right
