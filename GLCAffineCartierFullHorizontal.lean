import GLCAffineCartierFull
import GLCAffineCartierSignedEquivalence

/-!
# Horizontal sheaf maps need no matching lift

Fix two realized connection objects. Any map of their underlying module
sheaves comes from a unique matching map. The sole remaining condition
is the horizontal equation with the signed canonical line. Even in the
ambient operator category the action on forms is forced by the base map.
-/

open CategoryTheory AlgebraicGeometry Opposite
namespace GLCAffineCartier.Full
open TwoChart Geometry Descent Signed Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {P Q : Connections k p}
local notation "O" => ordinary k
local notation "T" => formFrame k
local notation "G" => forgetPairs k p ⋙ realize (ordinary k)
local notation "L" => realizeConnections k p
local notation:max "S" A:max => sheaf (forgetPair A)

theorem horizontal_lift (f : S P ⟶ S Q) :
    signedHorizontal (P := P) (Q := Q) f ↔
      ∃! a : P ⟶ Q, descend O (forgetMap a) = f := by
  obtain ⟨t, rfl, _⟩ := unique_matching f
  rw [matching_horizontal]
  exact existsUnique_congr fun _ => descend_injective.eq_iff.symm

theorem presented_iff (f : S P ⟶ S Q) :
    (∃ a : (present G).obj P ⟶ (present G).obj Q, a.val = f) ↔
      signedHorizontal (P := P) (Q := Q) f :=
  (arrow_iff (P := P) (Q := Q) f).trans (and_iff_right (unique_matching f).exists)

def horizontalEquiv (P Q : Connections k p) :
    (P ⟶ Q) ≃ { f : S P ⟶ S Q // signedHorizontal (P := P) (Q := Q) f } :=
  Equiv.ofBijective (fun a => ⟨descend O (forgetMap a),
    (matching_horizontal (P := P) (Q := Q) (forgetMap a)).mpr
      ⟨a, rfl, fun _ h => forget_injective h⟩⟩) (by
    constructor
    · intro a b h
      exact forget_injective (descend_injective (Subtype.ext_iff.mp h))
    · rintro ⟨f, hf⟩
      obtain ⟨a, ha, _⟩ := (horizontal_lift (P := P) (Q := Q) f).mp hf
      exact ⟨a, Subtype.ext ha⟩)

theorem pair_lift (u : S P ⟶ S Q) (v : forms P ⟶ forms Q)
    (h : Commutes (nabla P) (nabla Q) u v) :
    ∃! a : P ⟶ Q, descend O (forgetMap a) = u ∧ descend T (forgetMap a) = v := by
  have ht : tensorMap (P := P) (Q := Q) u = v :=
    tensor_unique u v (horizontal_tensor (P := P) (Q := Q) u v h)
  have hu : signedHorizontal (P := P) (Q := Q) u := by
    unfold signedHorizontal
    rw [ht]
    exact h
  obtain ⟨a, ha, uniq⟩ := (horizontal_lift (P := P) (Q := Q) u).mp hu
  refine ⟨a, ⟨ha, ?_⟩, fun b hb => uniq b hb.1⟩
  exact (tensor_descend (P := P) (Q := Q) (forgetMap a)).symm.trans
    ((congrArg (tensorMap (P := P) (Q := Q)) ha).trans ht)

private theorem bundle_lift {Z : Scheme.{u}} {A B : OperatorSheaf Z} {I : Type*}
    (l : I → (A ⟶ B)) (s : I → (A.source ⟶ B.source)) (t : I → (A.target ⟶ B.target))
    (hs : ∀ i, (l i).base = s i) (ht : ∀ i, (l i).form = t i)
    (h : ∀ a b, Commutes A.op B.op a b → ∃! i, s i = a ∧ t i = b) (u : A ⟶ B) :
    ∃! i, l i = u := by
  obtain ⟨i, ⟨ha, hb⟩, uniq⟩ := h u.base u.form u.horizontal
  refine ⟨i, OperatorMap.ext ((hs i).trans ha) ((ht i).trans hb), ?_⟩
  intro j he
  exact uniq j ⟨(hs j).symm.trans (congrArg (fun v : A ⟶ B => v.base) he),
    (ht j).symm.trans (congrArg (fun v : A ⟶ B => v.form) he)⟩

set_option maxHeartbeats 2000000 in
theorem operator_lift (u : (L).obj P ⟶ (L).obj Q) :
    ∃! a : P ⟶ Q, (L).map a = u :=
  bundle_lift (A := (L).obj P) (B := (L).obj Q) (I := P ⟶ Q) (L).map
    (fun a => descend O (forgetMap a)) (fun a => descend T (forgetMap a))
    base_map form_map (pair_lift (P := P) (Q := Q)) u

def operatorFullyFaithful (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    (realizeConnections k p).FullyFaithful where
  preimage u := (operator_lift u).exists.choose
  map_preimage u := (operator_lift u).exists.choose_spec
  preimage_map _ := (operator_lift _).unique (operator_lift _).exists.choose_spec rfl

theorem negative_horizontal (P : Connections k p) :
    signedHorizontal (P := P) (Q := P) (-𝟙 (S P)) := by
  have h : Commutes (nabla P) (nabla P) (-𝟙 (S P)) (-𝟙 (forms P)) := by
    intro U x
    exact (map_neg (nabla P U) x).symm
  unfold signedHorizontal
  rw [tensor_unique (P := P) (Q := P) _ _ (horizontal_tensor (P := P) (Q := P) _ _ h)]
  exact h

end
end GLCAffineCartier.Full
