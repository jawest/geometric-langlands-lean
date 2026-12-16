import GLCAssembleExtend

/-! # Transport of actual right mapping-space contractions through the comparison -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open MonoidalCategory PathExtension EndpointPath Reflection
open Cylinder (sides side side_eq)
variable {p : X ⟶ Y}

theorem Covers.cylinder (h : Covers p) (b : B ⊗ I ⟶ Y) (a : Fin 2 → (B ⟶ X))
    (q : ∀ j, a j ≫ p = endpoint _ j ≫ b) :
    ∃ H : B ⊗ I ⟶ X, H ≫ p = b ∧ ∀ j, endpoint _ j ≫ H = a j := by
  let u : Part p b := {
    dom := sides B
    val := fun z hz => (a (side hz)).app _ z.1
    nat := by
      intro t s φ z hz
      have e : side ((sides B).map φ hz) = side hz :=
        side_eq _ (congrArg (I.map φ) hz.choose_spec)
      rw [e]
      exact congrFun ((a (side hz)).naturality φ) z.1
    lies := by
      intro t z hz
      exact (congrFun (NatTrans.congr_app (q (side hz)) t) z.1).trans
        (congrArg (fun i => b.app t (z.1,i)) hz.choose_spec.symm) }
  obtain ⟨H,e,v⟩ := u.extend (h.solves _)
  refine ⟨H,e,fun j => ?_⟩
  apply NatTrans.ext
  funext t z
  let x : (B ⊗ I : SSet).obj t := (z,SSet.stdSimplex.const 1 j t)
  have hx : x ∈ (sides B).obj t := ⟨j,rfl⟩
  exact (v t x hx).trans (congrArg (fun i => (a i).app t z) (side_eq hx (j := j) rfl))

theorem Covers.up (h : Covers p) (hy : contracts Y) : contracts X := by
  obtain ⟨s,e⟩ := h.section_exists
  obtain ⟨c,H,h₀,h₁⟩ := hy
  let a : Fin 2 → (X ⟶ X) := Fin.cases (ChosenFiniteProducts.toUnit X ≫ c ≫ s) (fun _ => 𝟙 _)
  have q (j) : a j ≫ p = endpoint X j ≫ (p ▷ I) ≫ H := by
    rw [← Category.assoc,show endpoint _ j ≫ (p ▷ I) = p ≫ endpoint _ j from rfl,Category.assoc]
    fin_cases j
    · change (ChosenFiniteProducts.toUnit X ≫ c ≫ s) ≫ p = p ≫ endpoint _ 0 ≫ H
      rw [Category.assoc,Category.assoc,e,Category.comp_id,h₀]; rfl
    change (𝟙 X) ≫ p = p ≫ endpoint _ 1 ≫ H
    rw [h₁,Category.id_comp,Category.comp_id]
  obtain ⟨G,_,g⟩ := h.cylinder _ a q
  exact ⟨c ≫ s,G,g 0,g 1⟩

theorem Covers.down (h : Covers p) (hx : contracts X) : contracts Y := by
  obtain ⟨s,e⟩ := h.section_exists
  obtain ⟨c,H,h₀,h₁⟩ := hx
  refine ⟨c ≫ p,(s ▷ I) ≫ H ≫ p,?_,?_⟩
  · rw [← Category.assoc,show endpoint _ 0 ≫ (s ▷ I) = s ≫ endpoint _ 0 from rfl,
      Category.assoc,← Category.assoc (endpoint _ _),h₀]
    rfl
  rw [← Category.assoc,show endpoint _ 1 ≫ (s ▷ I) = s ≫ endpoint _ 1 from rfl,
    Category.assoc,← Category.assoc (endpoint _ _),h₁,Category.id_comp,e]

namespace Frame
variable (F : Frame P X Y B S)

/-- At any two comparison witnesses the actual right mapping spaces
are simultaneously contractible, with explicit simplicial contractions. -/
theorem transfer (h : F.Lifts) (k : F.Anchors) (z w : F.bridge _⦋0⦌) :
    contracts (Right.space (F.toSpan.app _ z) (F.toSpan.app _ w)) ↔
      contracts (Right.space (F.toGlued.app _ z) (F.toGlued.app _ w)) := by
  have a := (F.span_covers h).right z w
  have b := (F.glued_covers k).right z w
  exact ⟨fun e => b.down (a.up e),fun e => a.down (b.up e)⟩

theorem initial [SSet.Quasicategory P] (h : F.Lifts) (k : F.Anchors) (z : F.bridge _⦋0⦌)
    (hz : Span.Under.RightInitial (F.toSpan.app _ z)) :
    Span.Under.RightInitial (F.toGlued.app _ z) := by
  refine ⟨inferInstance,fun v => ?_⟩
  obtain ⟨w,rfl⟩ := F.glued_point k v
  exact (F.transfer h k z w).mp (hz.2 _)

end Frame
end GLCFoundations.CoherentNerve.Cocones.Assembly
