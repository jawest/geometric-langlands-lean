import GLCAffineCartierRecoveredSquare

/-!
# Full faithfulness on glued sheaves

The two projections of the equalizer detect equality of arrows.
Conversely the matching map recovered from compatible chart restrictions
induces the desired sheaf map via the equalizer lift in `descend`.
-/

open CategoryTheory AlgebraicGeometry GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.TwoChart (Side chartMap)
namespace GLCAffineCartier.Full
open TwoChart Geometry Descent Signed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

variable {k : Type u} [Field k] {P Q : Modules k}
local notation "O" => ordinary k
local notation "H" => intersection k
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

private theorem zero_adj (A : Modules k) :
    (schemeAdj j₀).homEquiv _ _ (recoverZero A).hom = fst O A :=
  ((schemeAdj j₀).homEquiv _ _).apply_symm_apply _

private theorem infinity_adj (A : Modules k) :
    (schemeAdj j₁).homEquiv _ _ (recoverInfinity A).hom = snd O A :=
  ((schemeAdj j₁).homEquiv _ _).apply_symm_apply _

theorem zero_iff (f : sheaf P ⟶ sheaf Q) (u : chartSheaf P.zero ⟶ chartSheaf Q.zero) :
    zeroPart f = u ↔ f ≫ fst O Q = fst O P ≫ (push j₀).map u := by
  rw [zeroPart, adjoint_iff, zero_adj, zero_adj]

theorem infinity_iff (f : sheaf P ⟶ sheaf Q) (v : chartSheaf P.infinity ⟶ chartSheaf Q.infinity) :
    infinityPart f = v ↔ f ≫ snd O Q = snd O P ≫ (push j₁).map v := by
  rw [infinityPart, adjoint_iff, infinity_adj, infinity_adj]

theorem restriction_ext {f g : sheaf P ⟶ sheaf Q} (h₀ : zeroPart f = zeroPart g)
    (h₁ : infinityPart f = infinityPart g) : f = g := by
  apply (square H (zeroFrame Q) (infinityFrame Q)).hom_ext
  · exact ((zero_iff f _).mp h₀).trans ((zero_iff g _).mp rfl).symm
  · exact ((infinity_iff f _).mp h₁).trans ((infinity_iff g _).mp rfl).symm

theorem zero_descend (t : P ⟶ Q) : zeroPart (descend O t) = chartArrow t.zero :=
  (zero_iff _ _).mpr (descend_fst O t)

theorem infinity_descend (t : P ⟶ Q) : infinityPart (descend O t) = chartArrow t.infinity :=
  (infinity_iff _ _).mpr (descend_snd O t)

theorem glue_iff (a : chartSheaf P.zero ⟶ chartSheaf Q.zero)
    (b : chartSheaf P.infinity ⟶ chartSheaf Q.infinity) :
    (∃! f : sheaf P ⟶ sheaf Q, zeroPart f = a ∧ infinityPart f = b) ↔
      Compatible (P := P) (Q := Q) a b := by
  constructor
  · rintro ⟨f, ⟨rfl, rfl⟩, _⟩
    exact restrictions_compatible f
  · intro h
    obtain ⟨t, rfl, rfl⟩ := recover_parts a b h
    exact ⟨descend O t, ⟨zero_descend t, infinity_descend t⟩, fun _ hg =>
      restriction_ext (hg.1.trans (zero_descend t).symm)
        (hg.2.trans (infinity_descend t).symm)⟩

abbrev ChartArrows (P Q : Modules k) :=
  { t : (chartSheaf P.zero ⟶ chartSheaf Q.zero) × (chartSheaf P.infinity ⟶ chartSheaf Q.infinity) //
    Compatible (P := P) (Q := Q) t.1 t.2 }

def restrictionEquiv (P Q : Modules k) : (sheaf P ⟶ sheaf Q) ≃ ChartArrows P Q :=
  Equiv.ofBijective (fun f => ⟨(zeroPart f, infinityPart f), restrictions_compatible f⟩) (by
    constructor
    · intro f g h
      exact restriction_ext (congrArg Prod.fst (Subtype.ext_iff.mp h))
        (congrArg Prod.snd (Subtype.ext_iff.mp h))
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨f, ⟨ha, hb⟩, _⟩ := (glue_iff (P := P) (Q := Q) a b).mpr h
      exact ⟨f, Subtype.ext (Prod.ext ha hb)⟩)

theorem unique_matching (f : sheaf P ⟶ sheaf Q) : ∃! t : P ⟶ Q, descend O t = f := by
  obtain ⟨t, h₀, h₁⟩ := recover_parts _ _ (restrictions_compatible f)
  have h : descend O t = f := restriction_ext ((zero_descend t).trans h₀.symm)
    ((infinity_descend t).trans h₁.symm)
  exact ⟨t, h, fun _ hu => descend_injective (hu.trans h.symm)⟩

instance ordinaryFull (k : Type u) [Field k] : (realize (ordinary k)).Full where
  map_surjective := fun f => (unique_matching f).exists

def fullyFaithful (k : Type u) [Field k] : (realize (ordinary k)).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

end
end GLCAffineCartier.Full
