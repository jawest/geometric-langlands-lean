import GLCTransferSplit
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}
open Span.Under hiding under target

variable {d : K ⟶ S} (v : K _⦋0⦌) (z : ConeData d 0)
abbrev leg := z.cells.app _ v

def namedLeg : (Cylinder.corner S (d.app _ v)) ⟶ (Cylinder.corner S z.tip) := by
  refine ⟨leg v z,?_,?_⟩
  · change S.map (SimplexCategory.δ (1 : Fin 2)).op (leg v z) = _
    rw [show SimplexCategory.δ (1 : Fin 2) = front 0 0 from by ext i : 3; fin_cases i; rfl]
    exact congrFun (NatTrans.congr_app z.base _) v
  change S.map (SimplexCategory.δ (0 : Fin 2)).op (leg v z) = _
  rw [show SimplexCategory.δ (0 : Fin 2) = Cocones.back 0 0 from by ext i : 3; fin_cases i; rfl]
  exact congrFun (NatTrans.congr_app z.tail _) v

variable {z} {w : ConeData d 0} {a : ConeData d 1}

theorem sides (h : (under d).δ 1 a = z) (g : (under d).δ 0 a = w) :
    S.δ 2 (a.cells.app _ v) = leg v z ∧ S.δ 0 (a.cells.app _ v) = a.tip ∧
    S.δ 1 (a.cells.app _ v) = leg v w := by
  subst z w
  constructor
  · change S.map (SimplexCategory.δ (2 : Fin 3)).op _ =
      S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))).op _
    rw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ 2 from
      by ext i : 3; fin_cases i <;> rfl]
  constructor
  · change S.map (SimplexCategory.δ (0 : Fin 3)).op _ = _
    rw [show SimplexCategory.δ (0 : Fin 3) = Cocones.back 0 1 from
      by ext i : 3; fin_cases i <;> rfl]
    exact congrFun (NatTrans.congr_app a.tail _) v
  change S.map (SimplexCategory.δ (1 : Fin 3)).op _ =
    S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))).op _
  rw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ 1 from
    by ext i : 3; fin_cases i <;> rfl]

def topEdge (h : (under d).δ 1 a = z) (g : (under d).δ 0 a = w) :
    (Cylinder.corner S z.tip) ⟶ (Cylinder.corner S w.tip) :=
  ⟨a.tip,congrArg ConeData.tip h,congrArg ConeData.tip g⟩

theorem leg_comp (h : (under d).δ 1 a = z) (g : (under d).δ 0 a = w) :
    Ho.gen (namedLeg v w) = Ho.gen (namedLeg v z) ≫ Ho.gen (topEdge h g) :=
  let t := sides v h g
  Ho.triangle (X := S) (a.cells.app (op ⦋0⦌) v) (namedLeg v z) (topEdge h g) (namedLeg v w) t.1 t.2.1 t.2.2

theorem top_iso {b : S _⦋1⦌} (h : (under d).δ 1 a = z) (g : (under d).δ 0 a = w)
    (l : Model b (leg v z)) (r : Model b (leg v w)) :
    IsIso (Cylinder.classOf S a.tip) := by
  obtain ⟨i,j,k⟩ := sides v h g
  rw [← j]
  exact l.compare r _ i k

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
