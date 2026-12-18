import GLCSpectralWeights

/-! # Ordinary finite subcoproduct factorization in a product category -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

/-- Factor through some finite subcoproduct, with all its legs prescribed. -/
def FiniteThrough {F : I → C} (c : Cofan F) {X : C} (f : X ⟶ c.pt) : Prop :=
  ∃ S : Finset I, ∃ b : Cofan (fun i : S => F i.val), Nonempty (IsColimit b) ∧
    ∃ g : X ⟶ b.pt, ∃ j : b.pt ⟶ c.pt, (∀ i, b.inj i ≫ j = c.inj i.val) ∧ g ≫ j = f

def Compact.{s} (X : C) : Prop :=
  ∀ (J : Type s) (F : J → C) (c : Cofan F), IsColimit c → ∀ f : X ⟶ c.pt, FiniteThrough c f

theorem via_chosen {F : I → C} {b c : Cofan F} (hb : IsColimit b) (hc : IsColimit c)
    {X : C} (f : X ⟶ c.pt) (h : ∀ g : X ⟶ b.pt, FiniteThrough b g) :
    FiniteThrough c f := by
  obtain ⟨S,t,ht,g,j,hj,e⟩ := h (f ≫ hc.desc b)
  refine ⟨S,t,ht,g,j ≫ hb.desc c,fun i => ?_,?_⟩
  · rw [← Category.assoc,hj]
    exact hb.fac c ⟨i.val⟩
  · have hi : hc.desc b ≫ hb.desc c = 𝟙 c.pt := by
      apply Cofan.IsColimit.hom_ext hc
      intro i
      change c.ι.app ⟨i⟩ ≫ _ = c.ι.app ⟨i⟩ ≫ _
      erw [← Category.assoc,hc.fac,hb.fac,Category.comp_id]
    rw [← Category.assoc,e,Category.assoc,hi,Category.comp_id]

/-- Two competing arrows can be used even without chosen zero morphisms. -/
theorem separates {F : I → C} {c : Cofan F} {X : C} {f : X ⟶ c.pt}
    (h : ∀ S : Finset I, ∃ Y : C, ∃ p q : c.pt ⟶ Y,
      (∀ i ∈ S, c.inj i ≫ p = c.inj i ≫ q) ∧ f ≫ p ≠ f ≫ q) :
    ¬FiniteThrough c f := by
  rintro ⟨S,b,⟨hb⟩,g,j,hj,rfl⟩
  obtain ⟨Y,p,q,hpq,hne⟩ := h S
  have he : j ≫ p = j ≫ q := by
    apply Cofan.IsColimit.hom_ext hb
    intro i
    rw [← Category.assoc, ← Category.assoc, hj]
    exact hpq i.val i.property
  exact hne (by rw [Category.assoc, Category.assoc, he])

def component {F : I → ℤ → C} (c : Cofan F) (d : ℤ) :
    Cofan (fun i => F i d) := Cofan.mk (c.pt d) (fun i => c.inj i d)

def pointwise {F : I → ℤ → C} (c : Cofan F) (hc : ∀ d, IsColimit (component c d)) :
    IsColimit c := by
  refine mkCofanColimit c (fun t d => Cofan.IsColimit.desc (hc d) (fun i => t.inj i d)) ?_ ?_
  · intro t i
    exact funext fun d => Cofan.IsColimit.fac (hc d) (fun j => t.inj j d) i
  · intro t m hm
    funext d
    apply Cofan.IsColimit.hom_ext (hc d)
    intro i
    rw [Cofan.IsColimit.fac]
    exact congrFun (hm i) d

def extendAt {X Y : ℤ → C} (a : ℤ) (h : ∀ d, d ≠ a → IsZero (X d))
    (f : X a ⟶ Y a) : X ⟶ Y :=
  fun d => if e : d = a then e.symm ▸ f else (h d e).to_ _

theorem extendAt_self {X Y : ℤ → C} (a : ℤ) (h : ∀ d, d ≠ a → IsZero (X d))
    (f : X a ⟶ Y a) : extendAt (Y := Y) a h f a = f := by
  simp [extendAt]

theorem ext_at {X Y : ℤ → C} (a : ℤ) (h : ∀ d, d ≠ a → IsZero (X d))
    {f g : X ⟶ Y} (he : f a = g a) : f = g := by
  funext d
  by_cases e : d = a
  · subst d; exact he
  · exact (h d e).eq_of_src _ _

end
end GLCSpectral.Weight
