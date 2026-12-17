import GLCSupportLatching
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

open MonoidalCategory Spaces.Straight


section
variable {B : Type u} [Category.{u} B] {D : B ⥤ SSet.{u}} {c : Cocone D}
    {P Y : SSet.{u}}

/-- Parameterized strict descent in the first variable via currying. -/
theorem param_ext (hc : IsColimit c) (x y : c.pt ⊗ P ⟶ Y)
    (h : ∀ b, c.ι.app b ▷ P ≫ x = c.ι.app b ▷ P ≫ y) : x = y := by
  have e : write x = write y := by
    apply hc.hom_ext
    intro b
    apply read_inj
    rw [read_pre,read_pre,read_write,read_write,h]
  exact (read_write x).symm.trans ((congrArg read e).trans (read_write y))

theorem param_glue (hc : IsColimit c) (f : ∀ b, D.obj b ⊗ P ⟶ Y)
    (h : ∀ {b d} (i : b ⟶ d), D.map i ▷ P ≫ f d = f b) :
    ∃! g : c.pt ⊗ P ⟶ Y, ∀ b, c.ι.app b ▷ P ≫ g = f b := by
  let w : Cocone D := {
    pt := Spaces.maps P Y
    ι := {
      app := fun b => write (f b)
      naturality := by
        intro i j a
        change D.map a ≫ write (f j) = write (f i) ≫ 𝟙 _
        rw [comp_id]
        apply read_inj
        rw [read_pre,read_write,read_write,h] } }
  have e (b) : c.ι.app b ▷ P ≫ read (hc.desc w) = f b := by
    rw [← read_pre,hc.fac]
    exact read_write _
  exact ⟨read (hc.desc w),e,fun x hx => param_ext hc x (read (hc.desc w)) fun b => (hx b).trans (e b).symm⟩
end

variable (A : Ch k) (b : Finset J) {P Y : SSet.{u}}

theorem compatible_family
    (f : ∀ s, atStage F A s ⊗ P ⟶ Y)
    (h : ∀ {s t} (i : s ≤ t), up F A i ▷ P ≫ f t = f s) :
    ∃! g : small F A ⊗ P ⟶ Y, ∀ s, enter F A s ▷ P ≫ g = f s :=
  param_glue (smallColimit F A) f (fun i => h (leOfHom i))

/-- Every strictly compatible simplex on the proper subsets, together
with an extending horn at b, extends across that horn at b. -/
theorem relative_horn [SSet.KanComplex Y] {n : ℕ} (i : Fin (n+2))
    (a : atStage F A b ⊗ (Λ[n+1,i] : SSet) ⟶ Y)
    (f : ∀ s : {s : Finset J // s < b}, atStage F A s.val ⊗ Δ[n+1] ⟶ Y)
    (h : ∀ {s t} (u : s ⟶ t), (lower F A b).map u ▷ (Δ[n+1] : SSet) ≫ f t = f s)
    (w : ∀ s : {s : Finset J // s < b}, up F A s.property.le ▷ (Λ[n+1,i] : SSet) ≫ a =
      atStage F A s.val ◁ Λ[n+1,i].ι ≫ f s) :
    ∃ g : atStage F A b ⊗ Δ[n+1] ⟶ Y, atStage F A b ◁ Λ[n+1,i].ι ≫ g = a ∧
      ∀ s : {s : Finset J // s < b}, up F A s.property.le ▷ (Δ[n+1] : SSet) ≫ g = f s := by
  letI := attach_mono F A b
  let c := colimit.isColimit (lower F A b)
  obtain ⟨d,hd,_⟩ := param_glue c f h
  have q : attach F A b ▷ (Λ[n+1,i] : SSet) ≫ a = latch F A b ◁ Λ[n+1,i].ι ≫ d := by
    apply param_ext c
    intro s
    have t : insertAt F A b s ▷ (Δ[n+1] : SSet) ≫ d = f s := hd s
    refine Eq.trans ?_ (Eq.trans (w s) ?_)
    · change insertAt F A b s ▷ _ ≫ _ = _
      rw [← assoc,← MonoidalCategory.comp_whiskerRight,insert_attach]
    rw [← t]
    rfl
  obtain ⟨g,e,l⟩ := Spaces.product_lift (attach F A b) i a d q
  refine ⟨g,e,fun s => ?_⟩
  rw [← insert_attach,MonoidalCategory.comp_whiskerRight,assoc,l]
  exact hd s

end GLCFoundations.FieldStages.Weights.FiniteSupport
