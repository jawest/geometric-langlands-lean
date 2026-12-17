import GLCAffineCartierRecoveredTensor

/-! A section has nonzero derivative independently of which recovery
of the two flat chart operators is used. -/

open CategoryTheory AlgebraicGeometry GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model chartMap Side)
namespace GLCAffineCartier.Recovery
open Regular Geometry Descent TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {M : (model k).Modules} {P Q : Connections k p}
  {L : FlatChart k p ((pull (chartMap k Side.zero)).obj M)}
  {R : FlatChart k p ((pull (chartMap k Side.infinity)).obj M)}

theorem realizes_self (P : Connections k p) :
    Realizes (zeroConnection P) (infinityConnection P) P (Iso.refl _) := by
  unfold Realizes
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem recovered_nonzero (e : M ≅ sheaf (forgetPair P)) (d : M ≅ sheaf (forgetPair Q))
    (he : Realizes L R P e) (hd : Realizes L R Q d) (U : (model k).Opens) (x : Sec M U)
    (hx : (recoveredOperator (P := Q) d).op U x ≠ 0) :
    (recoveredOperator (P := P) e).op U x ≠ 0 := by
  have h := (recovered_horizontal e d he hd (𝟙 M)).mpr (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  intro hz
  apply hx
  exact (h U x).symm.trans (by rw [hz, map_zero])

end
end GLCAffineCartier.Recovery
