import GLCPairRectStrict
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

local notation "N" => LinearPost.nerve k

def decode (g : Y ⟶ Z) (j : X ⟶ bundle g) : N _⦋2⦌ :=
  withPath (j ≫ proj g) g (pre j (walk g)) (pre_end g j)

theorem recover (T : N _⦋2⦌) : decode (short12 T) (first T) = T := by
  unfold decode
  simp only [(edges T).1,(edges T).2.2]
  exact reconstruct T

theorem decode_eq {A B C : Obj k} (g : Y ⟶ Z) (h : B ⟶ C)
    (j : X ⟶ bundle g) (l : A ⟶ bundle h)
    (e : edge g = edge h) (v : edge j = edge l) : decode g j = decode h l := by
  have s : Y = B := congrArg (fun t => t.obj (edgePoint 0)) e
  have t : Z = C := congrArg (fun t => t.obj (edgePoint 1)) e
  have r : X = A := congrArg (fun t => t.obj (edgePoint 0)) v
  subst A B C
  obtain rfl := edge_injective e
  obtain rfl := edge_injective v
  rfl

theorem faithful {T U : N _⦋2⦌} (e : (N).δ 0 T = (N).δ 0 U)
    (v : edge (first T) = edge (first U)) : T = U :=
  (recover T).symm.trans ((decode_eq _ _ _ _
    ((edge_arrow _).trans (e.trans (edge_arrow _).symm)) v).trans (recover U))

end GLCFoundations.PairRect
