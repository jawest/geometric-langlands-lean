import GLCAffineCartierFlatSheaf

/-!
# Cartier equivalence on the two chart-affine categories

Full faithfulness uses detection on the two pullbacks. Essential
surjectivity uses operator recovery for the single Laurent chain rule.
Compose with the ordinary sheaf equivalence and the matching equivalence.
-/

open CategoryTheory AlgebraicGeometry
open GLC1.ProjectiveLine.TwoChart (model)
namespace GLCAffineCartier.ChartAffine
open TwoChart Regular Geometry Recovery Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]

def glued (P : Connections k p) : FlatSheaf k p where
  carrier := sheaf (forgetPair P)
  zero := zeroConnection P
  infinity := infinityConnection P
  compatible := (admissible_iff _ _).mpr ⟨P, Iso.refl _, realizes_self P⟩

theorem glue_arrow {P Q : Connections k p} (f : (glued P).carrier ⟶ (glued Q).carrier) :
    Preserves (glued P) (glued Q) f ↔ ∃! g : P ⟶ Q, descend (ordinary k) (forgetMap g) = f :=
  (signed_charts (P := P) (Q := Q) f).symm.trans (Full.horizontal_lift f)

variable (k p)
local notation "G" => forgetPairs k p ⋙ realize (ordinary k)

def glueFlat : Connections k p ⥤ FlatSheaf k p where
  obj := glued
  map {P Q} f := ⟨(G).map f,
    (glue_arrow (P := P) (Q := Q) _).mpr ⟨f, rfl, fun _ h => (G).map_injective h⟩⟩
  map_id _ := Subtype.ext ((G).map_id _)
  map_comp _ _ := Subtype.ext ((G).map_comp _ _)

instance glueFlatFull : (glueFlat k p).Full where
  map_surjective {P Q} f := by
    obtain ⟨g, hg, _⟩ := (glue_arrow (P := P) (Q := Q) f.val).mp f.property
    exact ⟨g, Subtype.ext hg⟩

instance glueFlatFaithful : (glueFlat k p).Faithful where
  map_injective := fun h => (G).map_injective (Subtype.ext_iff.mp h)

instance glueFlatEssSurj : (glueFlat k p).EssSurj where
  mem_essImage A := by
    obtain ⟨P, e, h⟩ := (admissible_iff _ _).mp A.compatible
    exact ⟨P, ⟨(flatIso (A := A) (B := glued P) e h).symm⟩⟩

instance glueFlatIsEquivalence : (glueFlat k p).IsEquivalence where

def flatEquivalence : Connections k p ≌ FlatSheaf k p := (glueFlat k p).asEquivalence

def cartier : (OnCharts k).FullSubcategory ≌ FlatSheaf k p :=
  (onChartsEquivalence k).symm.trans
    ((matchingEquivalence k p).trans (flatEquivalence k p))

def moduleRoundTrip : 𝟭 (OnCharts k).FullSubcategory ≅
    (cartier k p).functor ⋙ (cartier k p).inverse := (cartier k p).unitIso

def flatRoundTrip : (cartier k p).inverse ⋙ (cartier k p).functor ≅
    𝟭 (FlatSheaf k p) := (cartier k p).counitIso

end
end GLCAffineCartier.ChartAffine
