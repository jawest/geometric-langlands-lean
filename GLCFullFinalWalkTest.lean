import GLCFullFinalWalk
import GLCFullFinalTest

/-! A change of frame acting on the actual non-strict final restriction. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FullFinal.Frame
open CoherentNerve Cocones FiniteSubcomplex WalkChange
open Poset (shape)
open Envelope (index)
open FieldStages.Weights SimplicialModule
open scoped FieldStages.Weights TensorProduct

section
variable {k : Type u} [Field k] {X Y Z : Ch k} {t : SimplexCategoryᵒᵖ}
abbrev M (X Y : Ch k) (t : SimplexCategoryᵒᵖ) := (mappingModule k X Y).obj t
def mul (x : M X Y t) (y : M Y Z t) : M X Z t := (sHomComp X Y Z).app t (x,y)
theorem comp (x : M X Y t) (y : M Y Z t) :
    mul x y = ((simplicialComp k X Y Z).app t).hom (y ⊗ₜ[k] x) :=
  mappingSSetEnrichment_comp k X Y Z (n := t.unop.len) x y

def sign (a b : Bool) (x : M X Y t) : M X Y t := if a = b then x else -x

theorem cancel (a b c : Bool) (x : M X Y t) (y : M Y Z t) :
    sign a c (mul x y) = mul (sign a b x) (sign b c y) := by
  rw [comp,comp]
  cases a <;> cases b <;> cases c <;>
    simp [sign,TensorProduct.neg_tmul,TensorProduct.tmul_neg]

variable {n : ℕ}

def twist (x : (ambient k) _⦋n⦌) (l : Fin (n+1) → Bool) : (ambient k) _⦋n⦌ where
  obj := x.obj
  map i j := {
    app t z := sign (l i.down) (l j.down) ((x.map i j).app t z)
    naturality := by
      intro t s θ
      funext z
      refine (congrArg (sign (l i.down) (l j.down) (X := x.obj i) (Y := x.obj j) (t := s))
        (congrFun ((x.map i j).naturality θ) z)).trans ?_
      unfold sign
      split
      · rfl
      exact (map_neg ((mappingModule k (x.obj i) (x.obj j)).map θ).hom _).symm }
  map_id i := by
    apply NatTrans.ext
    funext t z
    change sign _ _ _ = _
    rw [sign,if_pos rfl]
    exact congrFun (NatTrans.congr_app (x.map_id i) t) z
  map_comp i j m := by
    apply NatTrans.ext
    funext t z
    refine (congrArg (sign (l i.down) (l m.down) (X := x.obj i) (Y := x.obj m) (t := t))
      (congrFun (NatTrans.congr_app (x.map_comp i j m) t) z)).trans ?_
    exact cancel _ (l j.down) _ ((x.map i j).app t z.1) ((x.map j m).app t z.2)

/-- Each vertex has frame ±1. This defines the entire walking comparison,
including strings with several changes of frame. -/
def frames (k : Type u) [Field k] : ambient k ⊗ Walk ⟶ ambient k where
  app _ z := twist z.1 z.2.down
  naturality := by
    intro t s θ
    funext z
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

theorem constant (x : (ambient k) _⦋n⦌) (a : Bool) : twist x (fun _ => a) = x := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  rw [eqToHom_refl,Category.comp_id]
  apply NatTrans.ext
  funext t z
  change sign a a _ = _
  rw [sign,if_pos rfl]

end

open Test
open Square.Rational (N side coefficient coefficient_eq actualPath C)
open FiberCone.Cospan (line)
open FiniteSupport.Rational (copies)
open scoped Classical
attribute [local instance high] Preorder.smallCategory
attribute [local instance] Test.filtered Test.full Test.final

theorem zeroEdge {X Y : Ch ℚ} (l : Fin 2 → Bool) :
    twist (edge (0 : X ⟶ Y)) l = edge (0 : X ⟶ Y) := by
  let a := twist (edge (0 : X ⟶ Y)) l
  have aux (v : N _⦋1⦌) :
      homEquiv' _ _ (CoherentNerve.arrow (twist v l)) =
        sign (l 0) (l 1) (homEquiv' _ _ (CoherentNerve.arrow v)) := by
    unfold homEquiv' CoherentNerve.arrow
    rw [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  have e : homEquiv' X Y (CoherentNerve.arrow a) = sign (l 0) (l 1)
      (homEquiv' X Y (0 : X ⟶ Y)) :=
    (aux (edge (0 : X ⟶ Y))).trans
      (congrArg (fun f : X ⟶ Y => sign (l 0) (l 1) (homEquiv' X Y f)) (arrow_edge _))
  have h : CoherentNerve.arrow a = (0 : X ⟶ Y) := by
    apply (homEquiv' X Y).injective
    rw [e,mappingSimplicialCategory_vertex ℚ,map_zero]
    unfold sign
    split
    · rfl
    exact (neg_zero : -(0 : M X Y (op ⦋0⦌)) = 0)
  exact (edge_arrow a).symm.trans (congrArg edge h)

/-- Flip the frame at level zero only. -/
def labels : shape Index ⟶ Walk where
  app _ z := ULift.up (fun i => decide ((z.down.obj i).1 = 0))
  naturality _ _ _ := rfl

abbrev other := graph labels ≫ (changed 1 ▷ Walk) ≫ frames ℚ
abbrev movie := ((index row ≫ changed 1) ▷ Walk) ≫ frames ℚ

theorem start : graph (sheet _ false) ≫ movie = index row ≫ exampleAt 1 := by
  rw [← agrees]
  apply NatTrans.ext
  funext t x
  exact constant _ false

theorem finish : graph (index row ≫ labels) ≫ movie = index row ≫ other := rfl

abbrev bits (i : Fin 3) := decide (i = 0)
abbrev flipped := twist (side 1) bits

theorem read (s : Stage) (h : 3 ≤ s.card) :
    (index row ≫ exampleAt 1).app _ (shared s h) = side 1 ∧
    (index row ≫ other).app _ (shared s h) = flipped := by
  have a : (index row ≫ changed 1).app _ (shared s h) = side 1 :=
    (readShared 1 s h).trans (lower _ s)
  have l : ((index row ≫ labels).app _ (shared s h)).down = bits := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rw [← agrees]
    exact a
  · change twist ((index row ≫ changed 1).app _ (shared s h))
      ((index row ≫ labels).app _ (shared s h)).down = _
    rw [a,l]

theorem boundary (i : Fin 3) : N.δ i flipped = N.δ i (side 1) := by
  let l := fun j => bits ((SimplexCategory.δ i).toOrderHom j)
  change twist (N.δ i (side 1)) l = _
  unfold l
  have f := Square.Rational.side_faces 1
  fin_cases i
  · exact constant _ false
  · erw [f.2.2]
    exact zeroEdge _
  · erw [f.1]
    exact zeroEdge _

abbrev negPath : (mappingModule ℚ line C) _⦋1⦌ :=
  trianglePath (C := Ch ℚ) flipped

theorem path_sign : negPath = -actualPath 1 := rfl

open HomologicalComplex CochainComplex CochainComplex.HomComplex Preadditive
open FiberCone.Cospan (z)
def sample (a : (mappingModule ℚ line C) _⦋1⦌) : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  let y := ((simplexRead ℚ line C 1).hom a).v 0 (-1) (by decide)
  let p := (mappingCone.fst z).1.v (-1) 0 (by decide)
  (e.inv ≫ y ≫ p ≫ e.hom).hom (1 : ℚ)

theorem opposite : sample (actualPath 1) = 1 ∧ sample negPath = -1 := by
  refine ⟨coefficient_eq 1,?_⟩
  refine Eq.trans ?_ (congrArg Neg.neg (coefficient_eq 1))
  rw [path_sign]
  unfold sample coefficient
  dsimp only
  rw [map_neg,Cochain.neg_v,Preadditive.neg_comp,Preadditive.comp_neg]
  rfl

theorem distinct : side 1 ≠ flipped := by
  intro e
  have he {x y : N _⦋2⦌} (h : x = y) :
      HEq (trianglePath (C := Ch ℚ) x) (trianglePath (C := Ch ℚ) y) := by subst y; rfl
  have q : actualPath 1 = negPath := eq_of_heq (he e)
  exact (by decide : (1 : ℚ) ≠ -1) (opposite.1.symm.trans ((congrArg sample q).trans opposite.2))

theorem notStrict (f : ComposableArrows (Ch ℚ) 2) : flipped ≠ strict f := by
  intro e
  have g : ∃ x, trianglePath (C := Ch ℚ) flipped = (sHom _ _).σ 0 x := by
    rw [e]
    let v := f.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))
    exact ⟨homEquiv' _ _ v,(ConeRotation.constant_degen v).symm⟩
  obtain ⟨x,l⟩ := g
  change negPath = ((mappingModule ℚ line C).σ 0).hom x at l
  have q := opposite.2
  unfold sample at q
  dsimp only at q
  rw [l,simplexRead_degenerate] at q
  simp at q

/-- Literal agreement fails even on the specified full final row. Each
large support already detects opposite nondegenerate tracks on one boundary. -/
theorem signedRow (s : Stage) (h : 3 ≤ s.card) :
    let x := (index row ≫ exampleAt 1).app _ (shared s h)
    let y := (index row ≫ other).app _ (shared s h)
    x ≠ y ∧ (∀ i : Fin 3, N.δ i x = N.δ i y) ∧
    ∀ f : ComposableArrows (Ch ℚ) 2, x ≠ strict f ∧ y ≠ strict f := by
  dsimp only
  rw [(read s h).1,(read s h).2]
  refine ⟨distinct,fun i => (boundary i).symm,fun f => ⟨?_,notStrict f⟩⟩
  have a := nonstrict (family 1).choose (by decide : (1 : ℚ) ≠ 0) s f
  rwa [lower] at a

theorem unequal : index row ≫ exampleAt 1 ≠ index row ≫ other := by
  intro e
  obtain ⟨t,_,q⟩ := (Set.infinite_univ (α := Set ℕ)).exists_subset_card_eq 3
  exact (signedRow t q.ge).1 (congrFun (NatTrans.congr_app e _) _)

/-- Transfer the finite-support apex and every perfect-source comparison
through one coherent cylinder on the nonreflective row. -/
theorem transport :
    ∃ (x : ConeData (exampleAt 1) 0) (w : ConeData movie 0) (y : ConeData other 0),
      w.tip = x.tip ∧ y.tip = (FiniteSupport.cone copies).tip ∧
      (restrict _ start).app _ w = (restrict (index row) rfl).app _ x ∧
      (restrict _ finish).app _ w = (restrict (index row) rfl).app _ y ∧
      IsColimitVertex (exampleAt 1) x ∧ IsColimitVertex other y ∧
      ∀ A : Ch ℚ, PerfectNerve.Good A →
        IsColimitVertex (exampleAt 1 ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) ∧
        IsColimitVertex (other ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) y) := by
  obtain ⟨x,t,h,g⟩ := original 1
  obtain ⟨w,y,a,b,l,r,p,q⟩ := perfectWalk row row start finish h g
  exact ⟨x,w,y,a,b.trans t,l,r,h,p,fun A f => ⟨g A f,q A f⟩⟩

end GLCFoundations.FullFinal.Frame
