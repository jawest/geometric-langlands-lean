import GLCSpectralWeightTests

/-! # Coproduct evaluation and restriction to a single weight -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

variable {Z : C} (hz : IsZero Z) {F : I → ℤ → C} {c : Cofan F}

/-- Extend one component by zero across all other target weights. -/
def intoAt {X Y : ℤ → C} (d : ℤ) (h : ∀ i, i ≠ d → IsZero (Y i))
    (f : X d ⟶ Y d) : X ⟶ Y :=
  fun i => if e : i = d then e.symm ▸ f else (h i e).from_ _

theorem intoAt_self {X Y : ℤ → C} (d : ℤ) (h : ∀ i, i ≠ d → IsZero (Y i))
    (f : X d ⟶ Y d) : intoAt (X := X) d h f d = f := by simp [intoAt]

def fill {X : ℤ → C} {Y : C} (d : ℤ) (f : X d ⟶ Y) : X ⟶ fun _ => Y :=
  fun i => if e : i = d then e.symm ▸ f else hz.from_ _ ≫ hz.to_ _

theorem fill_self {X : ℤ → C} {Y : C} (d : ℤ) (f : X d ⟶ Y) :
    fill hz (X := X) d f d = f := by simp [fill]

theorem fill_pre {X Y : ℤ → C} {B : C} (d : ℤ) (f : Y d ⟶ B) (g : X ⟶ Y) :
    g ≫ fill hz (X := Y) d f = fill hz (X := X) d (g d ≫ f) := by
  funext i
  by_cases e : i = d
  · subst i
    rw [Pi.comp_apply,fill_self,fill_self]
  · simp only [Pi.comp_apply,fill,dif_neg e]
    rw [← Category.assoc,hz.eq_of_tgt (g i ≫ hz.from_ _) (hz.from_ _)]

include hz in
def componentColimit (h : IsColimit c) (d : ℤ) : IsColimit (component c d) := by
  let legs (t : Cofan (fun i => F i d)) (i : I) : F i ⟶ (fun _ => t.pt) :=
    fill hz d (t.inj i)
  refine mkCofanColimit _ (fun t => Cofan.IsColimit.desc h (legs t) d) ?_ ?_
  · intro t i
    exact (congrFun (Cofan.IsColimit.fac h (legs t) i) d).trans (fill_self hz (X := F i) d _)
  · intro t f hf
    have e : fill hz (X := c.pt) d f = Cofan.IsColimit.desc h (legs t) := by
      apply Cofan.IsColimit.hom_ext h
      intro i
      rw [Cofan.IsColimit.fac,fill_pre]
      exact congrArg (fill hz (X := F i) d) (hf i)
    exact (fill_self hz (X := c.pt) d f).symm.trans (congrFun e d)

include hz in
theorem evaluate_factor {X : ℤ → C} {f : X ⟶ c.pt} (h : FiniteThrough c f) (d : ℤ) :
    FiniteThrough (component c d) (f d) := by
  obtain ⟨S,b,⟨hb⟩,g,j,hj,e⟩ := h
  exact ⟨S,component b d,⟨componentColimit hz hb d⟩,g d,j d,fun i => congrFun (hj i) d,
    congrFun e d⟩

theorem compact_retract.{s} {X Y : C} (i : X ⟶ Y) (p : Y ⟶ X)
    (h : i ≫ p = 𝟙 X) (hc : Compact.{_,_,s} Y) : Compact.{_,_,s} X := by
  intro J G t ht f
  obtain ⟨S,b,hb,g,j,hj,e⟩ := hc J G t ht (p ≫ f)
  exact ⟨S,b,hb,i ≫ g,j,hj,by rw [Category.assoc,e,← Category.assoc,h,Category.id_comp]⟩

include hz in
theorem reflect_component.{s} {X : ℤ → C} (a : ℤ) (h : ∀ i, i ≠ a → IsZero (X i))
    (hc : Compact.{_,_,s} X) : Compact.{_,_,s} (X a) := by
  intro J G t ht f
  let b : Cofan (fun j => fun _ : ℤ => G j) := Cofan.mk (fun _ => t.pt) (fun j _ => t.inj j)
  have hb : IsColimit b := pointwise b (fun _ => ht)
  have e := evaluate_factor hz (hc _ _ b hb (extendAt (Y := b.pt) a h f)) a
  rw [extendAt_self] at e
  exact e

end
end GLCSpectral.Weight
