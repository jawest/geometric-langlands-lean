import GLCCylinderReflect

/-! # Initiality along an equivalence of cocone tips

The span is arbitrary. Reverse the tail projection, lift the two
inverse triangles and transport the contractions of outgoing mapping
spaces back through double reversal.
-/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
variable {X : SSet.{u}} {f g : X _⦋1⦌}

def oppositeTarget (f g : X _⦋1⦌) : reverse (under f g) ⟶ reverse X where
  app t := (target f g).app t
  naturality _ _ θ := (target f g).naturality (turn (Right.arr θ.unop)).op

theorem oppositeTarget_two [SSet.Quasicategory X] (f g : X _⦋1⦌) :
    RightTwo (oppositeTarget f g) := by
  let U := under f g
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
  have m : (w.map (target f g)).Matches b := by
    intro j hj
    rw [reverse_face] at he hd
    fin_cases j
    · exact (hj rfl).elim
    · exact hd
    exact he
  obtain ⟨a,ha,ea⟩ := target_zero f g w b m
  exact ⟨a,(reverse_face (S := U) 0 a).trans (ha 2 (by decide)),
    (reverse_face (S := U) 1 a).trans (ha 1 (by decide)),ea⟩

theorem witness_reverse (e : X _⦋1⦌) (h : Witness X e) : Witness (reverse X) e := by
  obtain ⟨a,b,ha,hb,hc,da,db⟩ := h
  have hs (x : X _⦋0⦌) : (reverse X).σ 0 x = X.σ 0 x := by
    change X.map (turn (SimplexCategory.σ 0)).op x = _
    rw [show turn (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 from
      by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _]
    rfl
  refine ⟨b,a,?_,?_,?_,?_,?_⟩ <;> simp only [reverse_face,hs]
  · exact hb
  · exact ha
  · exact hc.symm
  · exact db
  exact da

theorem double_reverse [SSet.Quasicategory X] (q : X _⦋0⦌) :
    RightInitial (X := reverse (reverse X)) q ↔ RightInitial (X := X) q := by
  have h (y : X _⦋0⦌) : Right.space (S := reverse (reverse X)) q y ≅ Right.space (S := X) q y :=
    mapsIso (unreverse X) rfl rfl
  letI := reverse_quasi X
  exact ⟨fun a => ⟨inferInstance,fun y => contracts_of_iso (h y).symm (a.2 y)⟩,
    fun b => ⟨reverse_quasi _,fun y => contracts_of_iso (h y) (b.2 y)⟩⟩

theorem transfer_initial [SSet.Quasicategory X] (e : (under f g) _⦋1⦌)
    (h : Witness X ((target f g).app _ e))
    (hi : RightInitial ((under f g).δ 1 e)) : RightInitial ((under f g).δ 0 e) := by
  let U := under f g
  letI : SSet.Quasicategory U := hi.1
  letI := reverse_quasi U
  have w : Lifted (reverse U) e :=
    (RightTwo.lifted (E := reverse U) (X := reverse X) (p := oppositeTarget f g) (e := e)
      (oppositeTarget_two f g) (witness_reverse (X := X) _ h)).some
  have a : RightInitial (X := reverse (reverse U)) ((reverse U).δ 0 e) := by
    rw [reverse_face]
    exact (double_reverse (X := U) _).mpr hi
  have b := w.terminal a
  rw [reverse_face] at b
  exact (double_reverse (X := U) _).mp b

end GLCFoundations.Cylinder
