import GLCTorusStabilization

/-! # A total homotopy equivalence from a vertical retraction -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
variable {k : Type u} [Field k]

variable {X Y : Double k} {f : X ⟶ Y} (s : ColumnData f)

def step (n : ℕ) : term Y (n+1) ⟶ term Y n :=
  ModuleCat.ofHom ((series s (n+2)).restrict (p := diagonal Y (n+1)) (q := diagonal Y n)
    (fun _ h => series_on s _ h))

def lowering (i j : ℕ) : (total Y).X i ⟶ (total Y).X j :=
  if h : j + 1 = i then h ▸ step s j else 0

theorem lowering_succ (n : ℕ) : lowering s (n+1) n = step s n := by
  rw [lowering, dif_pos rfl]

def totalDeformation : Homotopy (𝟙 (total Y)) (inverseChain s ≫ totalMap f) where
  hom := lowering s
  zero i j h := by change ¬j + 1 = i at h; rw [lowering, dif_neg h]
  comm i := by
    rw [Homotopy.dNext_cochainComplex, lowering_succ, total_d]
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, add_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have e := total_identity s (show On 0 x.val from x.property)
      rw [series_zero s _ x.property, map_zero, add_zero] at e
      exact e
    | succ n =>
      rw [Homotopy.prevD_succ_cochainComplex, lowering_succ, total_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (total_identity s x.property))

def totalEquiv : HomotopyEquiv (total X) (total Y) where
  hom := totalMap f
  inv := inverseChain s
  homotopyHomInvId := Homotopy.ofEq (total_inverse s)
  homotopyInvHomId := (totalDeformation s).symm

theorem total_quasiIso (data : ColumnData f) : QuasiIso (totalMap f) :=
  inferInstanceAs (QuasiIso (totalEquiv data).hom)

theorem comparison {A B : Diagram k} (g : A ⟶ B) (data : ColumnData (fullMap g)) :
    QuasiIso (onTotals g) := by
  letI := total_quasiIso data
  exact normalized_total_quasiIso g

end
end GLCTorusTotal
