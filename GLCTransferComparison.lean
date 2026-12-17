import GLCTransferAdjust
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

variable {h : p ≫ p = p} (s : Splitting p Y)

theorem forced {f : X ⟶ Y} {g : tel p ⟶ Y}
    (r : gen f = gen s.π) (u : gen f = gen (headMap p) ≫ gen g) :
    gen s.project = gen g := by
  obtain ⟨i,_,v⟩ := head_split s
  have q : gen (headMap p) ≫ gen s.project = gen (headMap p) ≫ gen g := by
    rw [← gen_comp,headMap,s.leg_project,← r]
    exact u
  have e := congrArg (fun b => i ≫ b) q
  dsimp only at e
  rw [← assoc,← assoc,v,id_comp,id_comp] at e
  exact e

abbrev signed (p : X ⟶ X) := Ordinal.chosen (repeatMap p)

theorem exact_comparison {z : ConeData (diagram p h) 0} {f : X ⟶ Y}
    (ty : z.tip = Right.point Y) (leg_eq : leg star z = edge f) (r : gen f = gen s.π) :
    let E := under (extended (repeatMap p))
    ∃ b : E _⦋1⦌, E.δ 1 b = signed p ∧ E.δ 0 b = (res p h).app _ z ∧
      b.tip = edge s.project := by
  let E := under (extended (repeatMap p))
  obtain ⟨a,i,j⟩ := Square.initial_edge (Ordinal.universal (repeatMap p))
    ((res p h).app (op ⦋0⦌) z)
  obtain ⟨g,e⟩ := chain_of_edge a.tip
    ((congrArg ConeData.tip i).trans (Ordinal.tip_eq _)) ((congrArg ConeData.tip j).trans ty)
  obtain ⟨l,m,n⟩ := sides zeroIndex i j
  have u := gen_triangle (headMap p) g f (a.cells.app (op ⦋0⦌) zeroIndex)
    ⟨l.trans (head_leg p),m.trans e,n.trans ((res_leg z).trans leg_eq)⟩
  obtain ⟨b,x,y,t⟩ := adjust a e (forced s r u)
  exact ⟨b,x.trans i,y.trans j,t⟩

/-- Full coherent colimit and an actual comparison over the specified
chain projection, starting at the original signed telescope cocone. -/
theorem colimit (s : Splitting p Y) (h : p ≫ p = p) :
    let E := under (extended (repeatMap p))
    ∃ (z : ConeData (diagram p h) 0) (f : X ⟶ Y) (b : E _⦋1⦌),
      IsColimitVertex (diagram p h) z ∧ z.tip = Right.point Y ∧
      leg star z = edge f ∧ Nonempty (Homotopy f s.π) ∧
      E.δ 1 b = signed p ∧ E.δ 0 b = (res p h).app _ z ∧
      b.tip = edge s.project ∧ IsIso (Cylinder.classOf E b) := by
  obtain ⟨z,f,hz,t,e,g⟩ := image_colimit (h := h) s
  obtain ⟨b,l,r,v⟩ := exact_comparison s t e g
  refine ⟨z,f,b,hz,t,e,(mappingGen_eq_iff k _ _).mp g,l,r,v,
    Square.between_initial _ ?_ ?_⟩
  · rw [l]; exact Ordinal.universal _
  rw [r]; exact preserves hz

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
