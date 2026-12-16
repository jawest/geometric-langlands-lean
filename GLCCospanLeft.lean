import GLCCospanOver

/-! # Incoming mapping spaces under reversal

Take right maps in the opposite. In the unreversed simplex the first
vertex is the source and the entire remaining face is constant at the target.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Reflection
open Right Span Span.Under
variable {S R : SSet.{u}} {m n : ℕ}

open MonoidalCategory PathExtension EndpointPath

abbrev incoming (x y : S _⦋0⦌) := Right.space (S := reverse S) y x

theorem incoming_faces {x y : S _⦋0⦌} (a : (incoming x y) _⦋n⦌) :
    S.map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op a.val = x ∧
    S.δ 0 a.val = S.map (collapse n).op y := by
  have et : turn (tip n) = SimplexCategory.const _ _ 0 := by
    ext i : 3
    exact Fin.rev_last _
  have ei : turn (initial n) = SimplexCategory.δ 0 := by
    ext i : 3
    simp [turn,initial,SimplexCategory.δ,Fin.rev_castSucc]
  constructor
  · rw [← et]
    exact a.property.2
  change S.map (SimplexCategory.δ 0).op a.val = _
  rw [← ei]
  exact a.property.1

private theorem nat (p : S ⟶ R) {r s : SimplexCategoryᵒᵖ} (θ : r ⟶ s) (x : S.obj r) :
    p.app s (S.map θ x) = R.map θ (p.app r x) := congrFun (p.naturality θ) x

variable {x y : S _⦋0⦌} {a b : R _⦋0⦌}

def onRight (p : S ⟶ R) (h : p.app _ x = a) (g : p.app _ y = b) :
    Right.space x y ⟶ Right.space a b where
  app _ z := ⟨p.app _ z.val, by
    constructor
    · rw [← nat,z.property.1,nat,h]
    rw [← nat,z.property.2,g]⟩
  naturality _ _ θ := by
    funext z
    exact Subtype.ext (nat p (extend (arr θ.unop)).op z.val)

def mapsIso (p : S ≅ R) (h : p.hom.app _ x = a) (g : p.hom.app _ y = b) :
    Right.space x y ≅ Right.space a b where
  hom := onRight p.hom h g
  inv := onRight p.inv (h ▸ congrFun (NatTrans.congr_app p.hom_inv_id _) x)
    (g ▸ congrFun (NatTrans.congr_app p.hom_inv_id _) y)
  hom_inv_id := by
    apply NatTrans.ext
    funext t z
    exact Subtype.ext (congrFun (NatTrans.congr_app p.hom_inv_id _) z.val)
  inv_hom_id := by
    apply NatTrans.ext
    funext t z
    exact Subtype.ext (congrFun (NatTrans.congr_app p.inv_hom_id _) z.val)

def contracts (X : SSet.{u}) : Prop :=
  ∃ (p : 𝟙_ SSet.{u} ⟶ X) (H : X ⊗ I ⟶ X),
    endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p ∧ endpoint _ 1 ≫ H = 𝟙 _

theorem contracts_of_iso (p : S ≅ R) (hr : contracts R) : contracts S := by
  obtain ⟨c,H,h₀,h₁⟩ := hr
  refine ⟨c ≫ p.inv,(p.hom ▷ I) ≫ H ≫ p.inv,?_,?_⟩
  · rw [← Category.assoc,show endpoint _ 0 ≫ (p.hom ▷ I) = p.hom ≫ endpoint _ 0 from rfl,
      Category.assoc,← Category.assoc (endpoint _ _),h₀]
    rfl
  rw [← Category.assoc,show endpoint _ 1 ≫ (p.hom ▷ I) = p.hom ≫ endpoint _ 1 from rfl,
    Category.assoc,← Category.assoc (endpoint _ _),h₁,Category.id_comp,Iso.hom_inv_id]

end GLCFoundations.CoherentNerve.Reflection
