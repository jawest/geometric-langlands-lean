import GLCTransferFaces
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}
open Span.Under hiding under target

/-- Retraction onto the leg in the homotopy category, with its
other composite prescribed by the idempotent. -/
def SplitsAt {C : Type*} [Category C] {A B : C} (a : A ⟶ A) (b : A ⟶ B) : Prop :=
  ∃ r : B ⟶ A, b ≫ r = a ∧ r ≫ b = 𝟙 B

theorem SplitsAt.iso {C : Type*} [Category C] {A B D : C} {a : A ⟶ A}
    {b : A ⟶ B} {c : A ⟶ D} (l : SplitsAt a b) (r : SplitsAt a c)
    (f : B ⟶ D) (e : b ≫ f = c) : IsIso f := by
  obtain ⟨u,hu,vu⟩ := l
  obtain ⟨v,hv,vv⟩ := r
  refine ⟨v ≫ b,?_,?_⟩
  · have h : f = u ≫ c := by rw [← e,← assoc,vu,id_comp]
    rw [h,assoc,← assoc c,hv,← hu,← assoc u,← assoc u b,vu,id_comp,vu]
  rw [assoc,e,vv]

def Model (a b : S _⦋1⦌) : Prop :=
  ∃ (x y : Ho.V S) (f : x ⟶ x) (g : x ⟶ y), f.edge = a ∧ g.edge = b ∧
    SplitsAt (Ho.gen f) (Ho.gen g)

theorem Model.read {a b : S _⦋1⦌} (h : Model a b)
    {x y : Ho.V S} (f : x ⟶ x) (g : x ⟶ y) (ef : f.edge = a) (eg : g.edge = b) :
    SplitsAt (Ho.gen f) (Ho.gen g) := by
  obtain ⟨u,v,q,r,qh,rh,h⟩ := h
  have ex : u = x := (r.src_eq.symm.trans (congrArg (S.δ 1) (rh.trans eg.symm))).trans g.src_eq
  have ey : v = y := (r.tgt_eq.symm.trans (congrArg (S.δ 0) (rh.trans eg.symm))).trans g.tgt_eq
  subst u v
  have eq : q = f := SSet.OneTruncation₂.Hom.ext (qh.trans ef.symm)
  have er : r = g := SSet.OneTruncation₂.Hom.ext (rh.trans eg.symm)
  rw [← eq,← er]
  exact h

theorem Model.compare {a b c : S _⦋1⦌} (l : Model a b) (r : Model a c)
    (t : S _⦋2⦌) (h : S.δ 2 t = b) (e : S.δ 1 t = c) :
    IsIso (Cylinder.classOf S (S.δ 0 t)) := by
  obtain ⟨x,y,f,g,ef,eg,hl⟩ := l
  have q : S.δ 1 (S.δ 0 t) = y := by
    rw [← show S.δ 0 (S.δ 2 t) = S.δ 1 (S.δ 0 t) from
      congrFun (S.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) t,h,← eg]
    exact g.tgt_eq
  let z : Ho.V S := S.δ 0 (S.δ 0 t)
  let v : y ⟶ z := ⟨S.δ 0 t,q,rfl⟩
  let w : x ⟶ z := ⟨S.δ 1 t,by
    change S.δ 1 (S.δ 1 t) = x
    rw [← show S.δ 1 (S.δ 2 t) = S.δ 1 (S.δ 1 t) from
      congrFun (S.δ_comp_δ (i := (1 : Fin 2)) le_rfl) t,h,← eg]
    exact g.src_eq,
    congrFun (S.δ_comp_δ (i := (0 : Fin 2)) le_rfl) t⟩
  have eq := Ho.triangle t g v w (h.trans eg.symm) rfl rfl
  exact (ConeRotation.gen_iff v).mpr (hl.iso (r.read f w ef e) _ eq.symm)

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
