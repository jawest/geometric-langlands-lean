import GLCCylinderLift

/-! # Relative cylinders for left fibrations over arbitrary simplicial sets -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {p : E ⟶ X} {b : M ⊗ I ⟶ X}

namespace Part
variable (u : Part p b)

def Complete : Prop := ∃ A : M.Subcomplex, u.dom = slab A

theorem upper (c : Set (Part p b)) (hc : ∀ v ∈ c, Complete v)
    (ht : IsChain (· ≤ ·) c) (hn : c.Nonempty) :
    ∃ v : Part p b, Complete v ∧ ∀ z ∈ c, z ≤ v := by
  let A : (M ⊗ I : SSet).Subcomplex := {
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
  refine ⟨⟨A,@pick,?_,fun _ h => h.choose.lies _ h.choose_spec.2⟩,?_,?_⟩
  · intro t s φ x h
    exact (spec _ _ _ h.choose_spec.1 (h.choose.dom.map φ h.choose_spec.2)).trans
      (h.choose.nat _ _ _)
  · let B : M.Subcomplex := {
      obj t x := ∃ v ∈ c, ∃ D : M.Subcomplex, v.dom = slab D ∧ x ∈ D.obj t
      map φ _ h := by
        obtain ⟨v,hv,D,e,h⟩ := h
        exact ⟨v,hv,D,e,D.map φ h⟩ }
    refine ⟨B,le_antisymm ?_ ?_⟩
    · rintro t x ⟨v,hv,e⟩
      obtain ⟨D,r⟩ := hc v hv
      change x ∈ v.dom.obj t at e
      rw [r] at e
      exact Or.imp (fun h => ⟨v,hv,D,r,h⟩) id e
    rintro t x (⟨v,hv,D,r,h⟩|h)
    · exact ⟨v,hv,by rw [r]; exact .inl h⟩
    obtain ⟨v,hv⟩ := hn
    obtain ⟨D,r⟩ := hc v hv
    exact ⟨v,hv,by rw [r]; exact .inr h⟩
  intro z hz
  exact ⟨fun _ _ h => ⟨z,hz,h⟩,fun _ _ h => spec _ _ z hz h⟩

theorem extend (hp : Left p) (h : Complete u) :
    ∃ f : M ⊗ I ⟶ E, f ≫ p = b ∧ ∀ t x (e : x ∈ u.dom.obj t), f.app t x = u.val x e := by
  obtain ⟨v,le,m⟩ := zorn_le_nonempty₀ {v : Part p b | Complete v}
    (fun c hc ht z hz => upper c (fun _ e => hc e) ht ⟨z,hz⟩) u h
  obtain ⟨A,hA⟩ := m.1
  have all : ∀ t x, x ∈ A.obj t := by
    by_contra! g
    have bad : ∃ n : ℕ, ∃ x : M _⦋n⦌, x ∉ A.obj _ := by
      obtain ⟨t,x,e⟩ := g
      exact ⟨t.unop.len,x,e⟩
    obtain ⟨x,hx⟩ := Nat.find_spec bad
    let c : Cell A (Nat.find bad) := ⟨x,hx,fun lt y => by
      by_contra d
      exact Nat.find_min bad lt ⟨y,d⟩⟩
    obtain ⟨w,vw,ew⟩ := v.add_cell c hp hA
    have j := (m.2 (show Complete w from ⟨_,ew⟩) vw).choose
    rw [ew,hA] at j
    have e : c.x ∈ (enlarge c).obj _ := .inr ⟨𝟙 _,by
      rw [Cell.atMap,op_id,FunctorToTypes.map_id_apply]⟩
    have r := j _ (show (x,SSet.stdSimplex.const 1 1 (op ⦋Nat.find bad⦌)) ∈
        (slab (enlarge c)).obj _ from .inl e)
    exact (by decide : (1 : Fin 2) ≠ 0) ((r.resolve_left hx) 0)
  have full (t) (x : (M ⊗ I : SSet).obj t) : x ∈ v.dom.obj t := by
    rw [hA]
    exact .inl (all _ _)
  refine ⟨{app := fun t x => v.val x (full t x)
           naturality := fun _ _ φ => funext (fun x => v.nat φ x _)},?_,le.choose_spec⟩
  apply NatTrans.ext
  funext t x
  exact v.lies _ _
end Part
end GLCFoundations.Cylinder
