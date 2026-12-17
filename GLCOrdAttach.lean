import GLCOrdGap

/-! The old part of the chosen simplex is exactly a horn.
Strict increase makes all its parametrizations unique. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {D : naturals.{u}.Subcomplex} {p : E ⟶ K} {b : naturals ⟶ K}

/-- The nondegenerate simplex on the enlarged support. -/
structure Attachment (D : naturals.{u}.Subcomplex) (n : ℕ) where
  gap : Gap D
  y : naturals.{u} _⦋n+2⦌
  i : Fin (n+3)
  inc : StrictMono y.down.obj
  supp : nodes y = tile gap.x
  pivot : y.down.obj i = startVal gap.x + 1
  pos : 0 < i
  last : i < Fin.last (n+2)

namespace Attachment
variable (a : Attachment D n)

theorem old (j : Kept a.i) : naturals.δ j.val a.y ∈ D.obj _ := by
  apply a.gap.old (a.supp ▸ monotone_nodes a.y (SimplexCategory.δ j.val).op)
    (a := a.y.down.obj j.val)
  · rw [← a.supp]; exact (mem_nodes _ _).mpr ⟨_,rfl⟩
  · rw [← a.pivot]
    exact fun e => j.property (a.inc.injective e)
  intro h
  obtain ⟨k,e⟩ := (mem_nodes _ _).mp h
  exact Fin.succAbove_ne j.val k (a.inc.injective e)

theorem avoid (cl : Closed D) (θ : t.unop ⟶ ⦋n+2⦌) (h : naturals.map θ.op a.y ∈ D.obj t) :
    ∃ j : Kept a.i, ∀ k, θ.toOrderHom k ≠ j.val := by
  obtain ⟨v,hv,ne,miss⟩ := a.gap.avoid cl h
    ((monotone_nodes a.y θ.op).trans (show nodes a.y ⊆ tile a.gap.x by rw [a.supp]))
  rw [← a.supp,mem_nodes] at hv
  obtain ⟨j,rfl⟩ := hv
  refine ⟨⟨j,fun e => ne (e ▸ a.pivot)⟩,fun k e => miss ((mem_nodes _ _).mpr ⟨k,?_⟩)⟩
  exact congrArg a.y.down.obj e

theorem cover {x : Word.{u} t} (h : nodes x ⊆ nodes a.y) :
    ∃ θ : t.unop ⟶ ⦋n+2⦌, naturals.map θ.op a.y = x := by
  choose r hr using fun i => (mem_nodes a.y _).mp (h ((mem_nodes x _).mpr ⟨i,rfl⟩))
  have m : Monotone r := by
    intro i j hij
    apply a.inc.le_iff_le.mp
    rw [hr,hr]
    exact leOfHom (x.down.map (homOfLE hij))
  refine ⟨SimplexCategory.Hom.mk ⟨r,m⟩,ULift.ext _ _ ?_⟩
  exact ComposableArrows.ext hr (fun _ _ => Subsingleton.elim _ _)

theorem unique {θ ψ : t.unop ⟶ ⦋n+2⦌} (e : naturals.map θ.op a.y = naturals.map ψ.op a.y) :
    θ = ψ := by
  ext i : 3
  exact a.inc.injective (congrArg (fun z : Word t => z.down.obj i) e)

def grow : naturals.{u}.Subcomplex where
  obj t z := z ∈ D.obj t ∨ nodes z ⊆ nodes a.y
  map φ _ h := h.imp (fun k => D.map φ k) (fun k => (monotone_nodes _ _).trans k)

theorem closed (h : Closed D) : Closed a.grow := by
  intro s t x hx y hy
  rcases hx with hx|hx
  · exact .inl (h hx hy)
  by_cases e : startVal x = startVal a.gap.x
  · apply Or.inr
    apply hy.trans
    rw [tile,e]
    exact Finset.insert_subset (a.supp.symm ▸ Finset.mem_insert_self _ _) hx
  have sub := hx.trans (show nodes a.y ⊆ tile a.gap.x by rw [a.supp])
  have l := (tile_bounds (x := a.gap.x) (sub (start_mem x))).1
  exact .inl (h (a.gap.old sub (contained _ (start_mem _)) (by omega)
    (fun u => e (le_antisymm (bounds u).1 l))) hy)
end Attachment

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
