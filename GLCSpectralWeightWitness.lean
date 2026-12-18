import GLCSpectralWeightCofan

/-! # Countable obstructions to ordinary compactness, independent of universe -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

variable {J : Type} {F : J → C} (c : Cofan F)

def lifted.{s} : Cofan (fun i : ULift.{s} J => F i.down) :=
  Cofan.mk c.pt (fun i => c.inj i.down)

def liftColimit.{s} (hc : IsColimit c) : IsColimit (lifted.{_,_,s} c) := by
  refine mkCofanColimit _ (fun t => Cofan.IsColimit.desc hc (fun i => t.inj ⟨i⟩)) ?_ ?_
  · intro t i
    exact Cofan.IsColimit.fac hc _ i.down
  · intro t m hm
    apply Cofan.IsColimit.hom_ext hc
    intro i
    rw [Cofan.IsColimit.fac]
    exact hm ⟨i⟩

def Obstruction {X : C} (f : X ⟶ c.pt) : Prop :=
  ∀ S : Finset J, ∃ Y : C, ∃ p q : c.pt ⟶ Y,
    (∀ i ∈ S, c.inj i ≫ p = c.inj i ≫ q) ∧ f ≫ p ≠ f ≫ q

theorem obstruction.{s} (hc : IsColimit c) {X : C} (f : X ⟶ c.pt)
    (h : Obstruction c f) : ¬Compact.{_,_,s} X := by
  classical
  intro small
  apply separates (c := lifted.{_,_,s} c) (f := f) _ (small _ _ _ (liftColimit c hc) f)
  intro S
  obtain ⟨Y,p,q,he,hne⟩ := h (S.image ULift.down)
  exact ⟨Y,p,q,fun i hi => he _ (Finset.mem_image_of_mem _ hi),hne⟩

theorem missing (S : Finset ℤ) : ∃ d : ℤ, d ∉ S := by
  let n := S.sup Int.natAbs
  refine ⟨↑(n+1),fun hd => ?_⟩
  have h : Int.natAbs (↑(n+1)) ≤ n := Finset.le_sup (f := Int.natAbs) hd
  omega

/-- Modify one component of an endomorphism. -/
def atEnd (X : ℤ → C) (d : ℤ) (q : X d ⟶ X d) : X ⟶ X :=
  fun j => if e : j = d then e.symm ▸ q else 𝟙 _

theorem atEnd_self (X : ℤ → C) (d : ℤ) (q : X d ⟶ X d) : atEnd X d q d = q := by
  simp [atEnd]

theorem atEnd_off (X : ℤ → C) (d : ℤ) (q : X d ⟶ X d) {j : ℤ} (h : j ≠ d) :
    atEnd X d q j = 𝟙 _ := by simp [atEnd,h]

end
end GLCSpectral.Weight
