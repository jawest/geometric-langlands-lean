import GLCPairRectPanel
import GLCPairRectGlue
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

theorem detect {f g : K ⟶ S} (e : ∀ b, f.app _ (generator b) = g.app _ (generator b)) :
    f = g := by
  have r (b : Bool) : leg b ≫ f = leg b ≫ g := by
    apply yonedaEquiv.injective
    unfold leg
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact e b
  apply NatTrans.ext
  funext t x
  rw [← cover x]
  exact congrFun (NatTrans.congr_app (r (tag x)) t) (word x)

theorem common (f : K ⟶ S) (b c : Bool) (i : Fin 2) :
    S.δ i (f.app _ (generator b)) = S.δ i (f.app _ (generator c)) := by
  have e : K.{u}.δ i (generator b) = K.δ i (generator c) := by
    apply ULift.ext
    apply ComposableArrows.ext₀
    fin_cases i <;> rfl
  exact (congrFun (f.naturality (SimplexCategory.δ i).op) _).symm.trans
    ((congrArg (f.app _) e).trans (congrFun (f.naturality (SimplexCategory.δ i).op) _))

local notation "N" => LinearPost.nerve k
variable {d : K.{u+1} ⟶ LinearPost.nerve k} (c : ConeData d 0)

abbrev cell (b : Bool) : N _⦋2⦌ := c.cells.app (op ⦋1⦌) (generator b)

theorem overlap_edges (b a : Bool) :
    (N).δ 0 (cell c b) = (N).δ 0 (cell c a) ∧ (N).δ 1 (cell c b) = (N).δ 1 (cell c a) := by
  constructor
  · exact (face1 0 _).symm.trans ((common c.cells b a 0).trans (face1 0 _))
  exact (face1 1 _).symm.trans ((common c.cells b a 1).trans (face1 1 _))

theorem base_edge (b : Bool) : (N).δ 2 (cell c b) = d.app _ (generator b) := by
  refine Eq.trans ?_ (congrFun (NatTrans.congr_app c.base _) (generator b))
  change _ = (N).map (front 1 0).op (cell c b)
  rw [show front 1 0 = SimplexCategory.δ (2 : Fin 3) from by ext i : 3; fin_cases i <;> rfl]
  rfl

def compare : K ⊗ Δ[1] ⟶ mixed N 0 :=
  paste (fun b => panel (cell c b)) fun b a i t y =>
    congrFun (NatTrans.congr_app
      (coincide (overlap_edges c b a).1 (overlap_edges c b a).2 i) t) y

theorem compare_app (b : Bool) (x y : (Δ[1] : SSet.{u+1}).obj t) :
    (compare c).app t ((leg b).app t x,y) = (panel (cell c b)).app t (x,y) :=
  paste_eval (fun a => panel (cell c a)) (fun l r i s z =>
    congrFun (NatTrans.congr_app
      (coincide (overlap_edges c l r).1 (overlap_edges c l r).2 i) s) z) b x y

end GLCFoundations.PairRect
