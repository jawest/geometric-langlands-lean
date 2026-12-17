import GLCApexLiftTest

/-! # Transport initiality across a lifted equivalence under a left fibration -/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
variable {X Y : SSet.{u}} (p : Y ⟶ X)

def flipProjection : reverse Y ⟶ reverse X where
  app t := p.app t
  naturality _ _ θ := p.naturality (turn (Right.arr θ.unop)).op

theorem flipProjection_two (hp : Cocones.Lifting.BeforeLast p) :
    RightTwo (flipProjection p) := by
  let U := Y
  intro e d b h he hd
  have u : U.δ 1 e = U.δ 1 d := by
    refine (reverse_face (S := U) 0 e).symm.trans ?_
    exact h.trans (reverse_face (S := U) 0 d)
  let w : Fan U (0 : Fin 3) := {
    face j _ := if j = 2 then e else d
    overlap := by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (hi rfl)
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
        | exact u }
  have m : (w.map p).Matches b := by
    intro j hj
    rw [reverse_face] at he hd
    fin_cases j
    · exact (hj rfl).elim
    · exact hd
    exact he
  obtain ⟨a,ha,ea⟩ := Cocones.Assembly.relative_fan hp (by decide : (0 : Fin 3) < Fin.last 2) w b m
  exact ⟨a,(reverse_face (S := U) 0 a).trans (ha 2 (by decide)),
    (reverse_face (S := U) 1 a).trans (ha 1 (by decide)),ea⟩

theorem push_initial (hp : Cocones.Lifting.BeforeLast p) (e : Y _⦋1⦌)
    (h : Witness X (p.app _ e))
    (hi : RightInitial (Y.δ 1 e)) : RightInitial (Y.δ 0 e) := by
  let U := Y
  letI : SSet.Quasicategory U := hi.1
  letI := reverse_quasi U
  have w : Lifted (reverse U) e :=
    (RightTwo.lifted (E := reverse U) (X := reverse X) (p := flipProjection p) (e := e)
      (flipProjection_two p hp) (witness_reverse (X := X) _ h)).some
  have a : RightInitial (X := reverse (reverse U)) ((reverse U).δ 0 e) := by
    rw [reverse_face]
    exact (double_reverse (X := U) _).mpr hi
  have b := w.terminal a
  rw [reverse_face] at b
  exact (double_reverse (X := U) _).mp b

end GLCFoundations.Cylinder
