import GLCLimitExact
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)

abbrev push (A : Ch k) (b : U ⟶ V) := normalizedActionMap k n (𝟙 A) b
abbrev pull (a : A ⟶ B) (U : Ch k) := normalizedActionMap k n a (𝟙 U)

abbrev shifted (A : Ch k) := ((Q).obj A)⟦(n : ℤ)⟧

def adj := (shiftEquiv' K (n : ℤ) (-(n : ℤ)) (add_neg_cancel _)).toAdjunction

/-- Move the negative target shift onto the source, so the triangle
used for exactness remains the original telescope triangle. -/
def encode (A U : Ch k) :
    mappingHomology k n A U ≃ (shifted n A ⟶ (Q).obj U) :=
  (normalizedShiftedHomEquiv k A U n).toEquiv.trans
    (((Iso.homCongr (Iso.refl _) (((Q).commShiftIso (-(n : ℤ))).app U))).trans
      ((adj (k := k) n).homEquiv ((Q).obj A) ((Q).obj U)).symm)

theorem decode_encode (x : mappingHomology k n A U) :
    (adj (k := k) n).homEquiv ((Q).obj A) ((Q).obj U) (encode n A U x) =
      normalizedShiftedHomEquiv k A U n x ≫ ((Q).commShiftIso (-(n : ℤ))).hom.app U := by
  rw [encode,Equiv.trans_apply,Equiv.trans_apply]
  refine (((adj (k := k) n).homEquiv ((Q).obj A) ((Q).obj U)).apply_symm_apply
    ((Iso.refl ((Q).obj A)).homCongr (((Q).commShiftIso (-(n : ℤ))).app U)
      (normalizedShiftedHomEquiv k A U n x))).trans ?_
  exact id_comp (normalizedShiftedHomEquiv k A U n x ≫ ((Q).commShiftIso (-(n : ℤ))).hom.app U)

theorem encode_push (b : U ⟶ V) (x : mappingHomology k n A U) :
    encode n A V ((push n A b).hom x) = encode n A U x ≫ (Q).map b := by
  apply ((adj (k := k) n).homEquiv ((Q).obj A) ((Q).obj V)).injective
  rw [decode_encode,Adjunction.homEquiv_naturality_right,decode_encode,
    push,normalizedActionMap,normalizedShiftedHomEquiv_naturality,(Q).map_id,id_comp,assoc,assoc]
  exact congrArg (fun h => normalizedShiftedHomEquiv k A U n x ≫ h)
    (((Q).commShiftIso (-(n : ℤ))).hom.naturality b)

theorem encode_zero (A U : Ch k) : encode n A U 0 = 0 := by
  apply ((adj (k := k) n).homEquiv ((Q).obj A) ((Q).obj U)).injective
  rw [decode_encode,map_zero,zero_comp,Adjunction.homEquiv_unit]
  change 0 = _ ≫ (CategoryTheory.shiftFunctor K (-(n : ℤ))).map 0
  rw [Functor.map_zero,comp_zero]

theorem push_comp (A : Ch k) (b : U ⟶ V) (c : V ⟶ W) :
    push n A b ≫ push n A c = push n A (b ≫ c) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (encode n A W).injective
  rw [ModuleCat.hom_comp,LinearMap.comp_apply,encode_push,encode_push,encode_push,
    assoc,Functor.map_comp]

theorem push_id (A U : Ch k) : push n A (𝟙 U) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (encode n A U).injective
  rw [encode_push,(Q).map_id,comp_id]
  rfl

end GLCFoundations.FieldStages.Weights.Telescope.Compact
