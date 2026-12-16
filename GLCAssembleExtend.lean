import GLCAssembleCell

/-! # Boundary lifting gives sections and relative extensions -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open scoped Classical
open Cylinder (Cell)
variable {M E : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {p : E ⟶ X} {b : M ⟶ X}

namespace Part

theorem upper (c : Set (Part p b)) (ht : IsChain (· ≤ ·) c) :
    ∃ v : Part p b, ∀ z ∈ c, z ≤ v := by
  let A : M.Subcomplex := {
    obj t x := ∃ v ∈ c, x ∈ v.dom.obj t
    map φ _ h := by obtain ⟨v,hv,h⟩ := h; exact ⟨v,hv,v.dom.map φ h⟩ }
  have eq (v w : Part p b) (hv : v ∈ c) (hw : w ∈ c)
      (t) x (e : x ∈ v.dom.obj t) (f : x ∈ w.dom.obj t) : v.val x e = w.val x f := by
    by_cases q : v = w
    · subst w; rfl
    rcases ht hv hw q with ⟨_,h⟩|⟨_,h⟩
    · exact (h t x e).symm
    exact h t x f
  let pick {t} x (h : x ∈ A.obj t) := h.choose.val x h.choose_spec.2
  have spec {t} x (h : x ∈ A.obj t) (v : Part p b) (hv : v ∈ c) (e : x ∈ v.dom.obj t) :
      pick x h = v.val x e := eq _ _ h.choose_spec.1 hv _ _ _ _
  refine ⟨⟨A,@pick,?_,fun _ h => h.choose.lies _ h.choose_spec.2⟩,?_⟩
  · intro t s φ x h
    exact (spec _ _ _ h.choose_spec.1 (h.choose.dom.map φ h.choose_spec.2)).trans
      (h.choose.nat _ _ _)
  intro z hz
  exact ⟨fun _ _ h => ⟨z,hz,h⟩,fun _ _ h => spec _ _ z hz h⟩

theorem extend (u : Part p b) (hp : Solves p b) :
    ∃ f : M ⟶ E, f ≫ p = b ∧ ∀ t x (e : x ∈ u.dom.obj t), f.app t x = u.val x e := by
  obtain ⟨v,le,m⟩ := zorn_le_nonempty₀ (Set.univ : Set (Part p b))
    (fun c _ ht _ _ => by obtain ⟨v,hv⟩ := upper c ht; exact ⟨v,trivial,hv⟩) u trivial
  have full : ∀ t x, x ∈ v.dom.obj t := by
    by_contra! g
    have bad : ∃ n : ℕ, ∃ x : M _⦋n⦌, x ∉ v.dom.obj _ := by
      obtain ⟨t,x,e⟩ := g
      exact ⟨t.unop.len,x,e⟩
    obtain ⟨x,hx⟩ := Nat.find_spec bad
    let c : Cell v.dom (Nat.find bad) := ⟨x,hx,fun lt y => by
      by_contra d
      exact Nat.find_min bad lt ⟨y,d⟩⟩
    obtain ⟨w,vw,ew⟩ := v.add hp c
    exact hx ((m.2 (Set.mem_univ w) vw).choose _ ew)
  refine ⟨{app := fun t x => v.val x (full t x)
           naturality := fun _ _ φ => funext (fun x => v.nat φ x _)},?_,le.choose_spec⟩
  apply NatTrans.ext
  funext t x
  exact v.lies _ _

end Part

theorem Part.section_of_solves (hp : Part.Solves p (𝟙 _)) : ∃ s : X ⟶ E, s ≫ p = 𝟙 X := by
  let v : Part p (𝟙 X) := {
    dom := ⊥
    val := fun _ h => False.elim h
    nat := fun _ _ h => False.elim h
    lies := fun _ h => False.elim h }
  obtain ⟨s,e,_⟩ := v.extend hp
  exact ⟨s,e⟩

theorem Covers.solves (hp : Covers p) (b : M ⟶ X) : Part.Solves p b :=
  fun u _ c => u.solve hp c

theorem Covers.section_exists (hp : Covers p) : ∃ s : X ⟶ E, s ≫ p = 𝟙 X :=
  Part.section_of_solves (hp.solves _)

end GLCFoundations.CoherentNerve.Cocones.Assembly
