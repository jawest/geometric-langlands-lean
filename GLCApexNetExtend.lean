import GLCApexNetCell
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {x : Local d} {p : P ⟶ Index K}

namespace Draft

theorem upper (c : Set (Draft x p)) (ht : IsChain (· ≤ ·) c) :
    ∃ b : Draft x p, ∀ a ∈ c, a ≤ b := by
  let A : P.Subcomplex := {
    obj t z := ∃ a ∈ c, z ∈ a.dom.obj t
    map φ _ h := by obtain ⟨a,ha,h⟩ := h; exact ⟨a,ha,a.dom.map φ h⟩ }
  have eq (v w : Draft x p) (hv : v ∈ c) (hw : w ∈ c)
      (t) z (e : z ∈ v.dom.obj t) (f : z ∈ w.dom.obj t) i l :
      v.val z e i l = w.val z f i l := by
    by_cases q : v = w
    · subst w; rfl
    rcases ht hv hw q with ⟨_,h⟩|⟨_,h⟩
    · exact (h t z e i l).symm
    exact h t z f i l
  let pick {t} z (h : z ∈ A.obj t) := h.choose.val z h.choose_spec.2
  have spec {t} z (h : z ∈ A.obj t) (v : Draft x p) (hv : v ∈ c) (e : z ∈ v.dom.obj t) i l :
      pick z h i l = v.val z e i l := eq _ _ h.choose_spec.1 hv _ _ _ _ i l
  refine ⟨⟨A,@pick,fun z h => h.choose.lower z h.choose_spec.2,
    ?_,fun z h => h.choose.base z h.choose_spec.2⟩,?_⟩
  · intro t s φ z h i l
    exact (spec _ _ _ h.choose_spec.1 (h.choose.dom.map φ h.choose_spec.2) _ _).trans
      (h.choose.nat _ _ _ i l)
  intro v hv
  exact ⟨fun _ _ h => ⟨v,hv,h⟩,fun _ _ h => spec _ _ v hv h⟩

/-- Extend over the whole parameter shape, fixing all old mixed cells.
Taking p to be projection from a product allows additional parameters. -/
theorem extend (a : Draft x p) :
    ∃ b : Draft x p, a ≤ b ∧ ∀ t z, z ∈ b.dom.obj t := by
  obtain ⟨v,le,m⟩ := zorn_le_nonempty₀ (Set.univ : Set (Draft x p))
    (fun c _ ht _ _ => by obtain ⟨v,hv⟩ := upper c ht; exact ⟨v,trivial,hv⟩) a trivial
  refine ⟨v,le,?_⟩
  by_contra! g
  have bad : ∃ n : ℕ, ∃ z : P _⦋n⦌, z ∉ v.dom.obj _ := by
    obtain ⟨t,z,e⟩ := g
    exact ⟨t.unop.len,z,e⟩
  obtain ⟨z,hz⟩ := Nat.find_spec bad
  let c : Cell v.dom (Nat.find bad) := ⟨z,hz,fun lt y => by
    by_contra d
    exact Nat.find_min bad lt ⟨y,d⟩⟩
  obtain ⟨w,vw,ew⟩ := v.add c
  exact hz ((m.2 (Set.mem_univ w) vw).choose _ ew)

def empty (x : Local d) (p : P ⟶ Index K) : Draft x p where
  dom := ⊥
  val _ h := False.elim h
  lower _ h := False.elim h
  nat _ _ h := False.elim h
  base _ h := False.elim h
end Draft

end GLCFoundations.ApexNet
