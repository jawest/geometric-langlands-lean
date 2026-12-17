import GLCAffineCartierAdmissible

/-! Horizontality on each actual chart pullback detects the signed
horizontal equation on every open after object recovery. -/

open CategoryTheory AlgebraicGeometry Opposite GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model chartMap Side)
namespace GLCAffineCartier.Recovery
open Regular Geometry Descent Signed TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

section
variable {Z : Scheme.{u}} {M N S T : Z.Modules}
  {A : SectionOp M} {B : SectionOp N} {C : SectionOp S} {D : SectionOp T}

theorem horizontal_inv (e : M ≅ S) (h : Horizontal A C e.hom) : Horizontal C A e.inv := by
  intro U x
  have t := congrArg (e.inv.val.app (op U)) (h U (e.inv.val.app (op U) x))
  rw [iso_cancel, show e.hom.val.app (op U) (e.inv.val.app (op U) x) = x from
    iso_cancel e.symm U x] at t
  exact t.symm

theorem horizontal_conjugate (e : M ≅ S) (d : N ≅ T)
    (he : Horizontal A C e.hom) (hd : Horizontal B D d.hom) (f : M ⟶ N) :
    Horizontal C D (e.inv ≫ f ≫ d.hom) ↔ Horizontal A B f := by
  constructor
  · intro h
    have t := horizontal_comp he (horizontal_comp h (horizontal_inv d hd))
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] using t
  · exact fun h => horizontal_comp (horizontal_inv e he) (horizontal_comp h hd)

end

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {P Q : Connections k p}
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation:max "S" A:max => sheaf (forgetPair A)

theorem signed_charts (f : S P ⟶ S Q) :
    signedHorizontal (P := P) (Q := Q) f ↔
      Horizontal (zeroConnection P).D (zeroConnection Q).D ((pull j₀).map f) ∧
      Horizontal (infinityConnection P).D (infinityConnection Q).D ((pull j₁).map f) := by
  obtain ⟨t, rfl, _⟩ := Full.unique_matching f
  rw [matching_horizontal, lift_iff, ← chart_horizontal, ← chart_horizontal,
    ← Full.zero_descend, ← Full.infinity_descend]
  exact and_congr
    (horizontal_conjugate _ _ (recover_zero P).1 (recover_zero Q).1 _)
    (horizontal_conjugate _ _ (recover_infinity P).1 (recover_infinity Q).1 _)

variable {M N : (model k).Modules}
  {L : FlatChart k p ((pull (chartMap k Side.zero)).obj M)}
  {R : FlatChart k p ((pull (chartMap k Side.infinity)).obj M)}
  {L' : FlatChart k p ((pull (chartMap k Side.zero)).obj N)}
  {R' : FlatChart k p ((pull (chartMap k Side.infinity)).obj N)}

theorem recovered_charts (e : M ≅ S P) (d : N ≅ S Q)
    (he : Realizes L R P e) (hd : Realizes L' R' Q d) (f : M ⟶ N) :
    signedHorizontal (P := P) (Q := Q) (e.inv ≫ f ≫ d.hom) ↔
      Horizontal L.D L'.D ((pull j₀).map f) ∧ Horizontal R.D R'.D ((pull j₁).map f) := by
  rw [signed_charts, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact and_congr
    (horizontal_conjugate ((pull j₀).mapIso e) ((pull j₀).mapIso d) he.1 hd.1 _)
    (horizontal_conjugate ((pull j₁).mapIso e) ((pull j₁).mapIso d) he.2 hd.2 _)

end
end GLCAffineCartier.Recovery
