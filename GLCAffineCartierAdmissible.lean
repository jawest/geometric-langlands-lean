import GLCAffineCartierReadBack
import GLCAffineCartierRebase

/-! Exact image criterion for a module sheaf with p-flat operators
on the two chart pullbacks. The module condition is exactly OnCharts.
The single additional compatibility is tested on the Laurent transition
computed from horizontal affine presentations. -/

open CategoryTheory AlgebraicGeometry GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Recovery
open Punctured TwoChart Geometry Regular Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p] {M : (model k).Modules}
  (L : FlatChart k p ((pull (chartMap k Side.zero)).obj M))
  (R : FlatChart k p ((pull (chartMap k Side.infinity)).obj M))
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

theorem onCharts_flat_iff :
    OnCharts k M ↔ ∃ (C D : Chart (diffOpen k p))
      (a : (pull j₀).obj M ≅ chartSheaf (forgetChart C))
      (b : (pull j₁).obj M ≅ chartSheaf (forgetChart D)),
      Horizontal L.D (chartAction C) a.hom ∧ Horizontal R.D (chartAction D) b.hom := by
  constructor
  · intro h
    obtain ⟨C, a, ha⟩ := flat_charts h Side.zero L
    obtain ⟨D, b, hb⟩ := flat_charts h Side.infinity R
    exact ⟨C, D, a, b, ha, hb⟩
  · rintro ⟨C, D, a, b, _, _⟩ s
    cases s
    · exact ⟨(forgetChart C).affine, ⟨a⟩⟩
    · exact ⟨(forgetChart D).affine, ⟨b⟩⟩

def Admissible : Prop :=
  ∃ (C D : Chart (diffOpen k p))
    (a : (pull j₀).obj M ≅ chartSheaf (forgetChart C))
    (b : (pull j₁).obj M ≅ chartSheaf (forgetChart D)),
    Horizontal L.D (chartAction C) a.hom ∧ Horizontal R.D (chartAction D) b.hom ∧
      Compatible C D a b

theorem admissible_onCharts (h : Admissible L R) : OnCharts k M := by
  obtain ⟨C, D, a, b, ha, hb, _⟩ := h
  exact (onCharts_flat_iff L R).mpr ⟨C, D, a, b, ha, hb⟩

theorem admissible_iff :
    Admissible L R ↔
      ∃ (P : Connections k p) (e : M ≅ sheaf (forgetPair P)), Realizes L R P e := by
  constructor
  · rintro ⟨C, D, a, b, ha, hb, h⟩
    exact connection_recovery L R C D a b ha hb h
  · rintro ⟨P, e, h₀, h₁⟩
    exact ⟨P.zero, P.infinity,
      (pull j₀).mapIso e ≪≫ recoverZero (forgetPair P),
      (pull j₁).mapIso e ≪≫ recoverInfinity (forgetPair P),
      horizontal_comp h₀ (recover_zero P).1, horizontal_comp h₁ (recover_infinity P).1,
      compatible_of_iso P e⟩

theorem operator_recovery (h : Admissible L R) :
    ∃ (P : Connections k p) (e : M ≅ sheaf (forgetPair P)), Realizes L R P e ∧
      (realizeConnections k p).essImage (rebase (A := (realizeConnections k p).obj P) e) := by
  obtain ⟨P, e, he⟩ := (admissible_iff L R).mp h
  exact ⟨P, e, he, P, ⟨(rebaseIso (A := (realizeConnections k p).obj P) e).symm⟩⟩

end
end GLCAffineCartier.Recovery
