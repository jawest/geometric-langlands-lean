import GLCTrackLast
import GLCCylinderTerminal

/-! On the one-vertex restriction, read the joined simplex as the
incoming mapping space. The tail block is reversed, without reversing
the original triangle. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open PathExtension EndpointPath
variable {S K E D : SSet.{u}} {p n m : ℕ}

theorem front_single (n : ℕ) : front 0 n = SimplexCategory.const _ _ 0 := by
  ext i : 3
  fin_cases i
  rfl

theorem back_single (n : ℕ) : back 0 n = SimplexCategory.δ 0 := by
  ext i : 3
  change (⟨1+i.val,_⟩ : Fin (n+2)) = (0 : Fin (n+2)).succAbove i
  rw [Fin.succAbove_zero]
  exact Fin.ext (Nat.add_comm _ _)

variable (d : Δ[0] ⟶ S) (U : S _⦋0⦌)

def single : reverse (fixedAt d U) ⟶ Cylinder.Inc (SSet.yonedaEquiv d) U where
  app t x := Cylinder.write _ _ ⟨⟨read x.val,by
    have q := read_base x.val
    rw [front_single] at q
    exact q⟩,by
    have h := (read_tip x.val).trans x.property
    rw [back_single] at h
    exact h⟩
  naturality := by
    intro i j θ
    funext x
    apply Subtype.ext
    change read (ConeData.pull (turn (Right.arr θ.unop)) (d:=d) x.val) =
      S.map (turn (Right.extend (Right.arr θ.unop))).op (read x.val)
    rw [read_pull,both_zero,Cylinder.turn_extend]

theorem single_bij (t : SimplexCategoryᵒᵖ) : Function.Bijective ((single d U).app t) := by
  constructor
  · intro x y e
    exact Subtype.ext (read_inj (congrArg Subtype.val e))
  intro a
  have h := Reflection.incoming_faces (S:=S) (n:=t.unop.len) a
  have b := h.1
  rw [← front_single] at b
  refine ⟨⟨Cocones.pack d a.val b,?_⟩,Subtype.ext (read_pack d _ b)⟩
  change S.map (back 0 t.unop.len).op a.val = _
  rw [back_single]
  exact h.2

def singletonIso : reverse (fixedAt d U) ≅ Cylinder.Inc (SSet.yonedaEquiv d) U :=
  NatIso.ofComponents (fun t => Equiv.toIso (Equiv.ofBijective _ (single_bij d U t)))
    (fun θ => (single d U).naturality θ)

theorem iso_covers (f : E ⟶ D) (h : Covers f) (e : D ≅ K) : Covers (f ≫ e.hom) := by
  constructor
  · intro y
    obtain ⟨a,b⟩ := h.point (e.inv.app _ y)
    exact ⟨a,(congrArg (e.hom.app _) b).trans (congrFun (NatTrans.congr_app e.inv_hom_id _) y)⟩
  intro n w y z
  have b : (w.map f).Matches (e.inv.app _ y) := by
    intro j
    have v : K.δ j y = e.hom.app _ (f.app _ (w.face j)) := z j
    exact (congrFun (e.inv.naturality (SimplexCategory.δ j).op) y).symm.trans
      ((congrArg (e.inv.app _) v).trans
        (congrFun (NatTrans.congr_app e.hom_inv_id _) (f.app _ (w.face j))))
  obtain ⟨x,r,s⟩ := h.lift w _ b
  exact ⟨x,r,(congrArg (e.hom.app _) s).trans (congrFun (NatTrans.congr_app e.inv_hom_id _) y)⟩

end GLCFoundations.FilteredField.CoherentThree.Slice
