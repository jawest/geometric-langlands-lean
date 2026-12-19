import GLCEqualRectCompare
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k
namespace Steps
variable {T : Bool → (LinearPost.nerve k) _⦋3⦌} (p : Steps T)
abbrev rel (b : Bool) := (N).δ 3 (p.middle b)

theorem strict_arrow (b : Bool) : edge (p.j b) = edge (first (p.rel b)) := by
  have m : (N).δ 3 (p.bottom b) = replacement (p.rel b) := by
    refine (congrArg ((N).δ 3) (p.s2 b).symm).trans ?_
    refine ((N).δ_comp_δ_apply (i:=2) (j:=3) (by decide) (p.source b)).symm.trans ?_
    exact (congrArg ((N).δ 2) (p.s4 b)).trans (bridge_faces _).2.2.1
  refine (triangle_faces (p.j b) p.cofork.π).1.symm.trans ?_
  rw [← (p.bottom_faces b).2.2,m]
  exact (triangle_faces _ _).1

theorem same_target (b a : Bool) : (N).δ 0 (p.rel b) = (N).δ 0 (p.rel a) := by
  have e (i : Bool) : (N).δ 0 (p.middle i) = (N).δ 0 p.wall := by
    rw [← p.s1,← p.s0 i]
    exact (N).δ_comp_δ_apply (i:=0) (j:=0) (by decide) _
  exact (DoubleRect.cap (p.middle b) 0).trans
    ((congrArg ((N).δ 2) ((e b).trans (e a).symm)).trans
      (DoubleRect.cap (p.middle a) 0).symm)

/-- A common strict arrow would force equal input tracks, even if
their entire boundaries already agreed. -/
theorem remembers (e : Compatible T) {b a : Bool} (h : p.j b = p.j a) :
    HEq (trianglePath ((N).δ 3 (T b))) (trianglePath ((N).δ 3 (T a))) := by
  have v : p.rel b = p.rel a := PairRect.faithful (p.same_target b a)
    ((p.strict_arrow b).symm.trans ((congrArg edge h).trans (p.strict_arrow a)))
  have u : Tracks (projected ((N).δ 0 (T b))) (p.rel b) ((N).δ 3 (T b)) := p.tracks b
  rw [(e b a).1,v] at u
  exact u.unique (p.tracks a)

theorem moving (b : Bool) :
    (N).δ 0 ((N).δ 3 ((N).δ 0 (p.target b))) = projected ((N).δ 0 (T b)) ∧
    (N).δ 0 ((N).δ 3 ((N).δ 4 (p.source b))) = projected (p.rel b) ∧
    IsIso (gen (proj (short12 ((N).δ 0 (T b))))) ∧
    IsIso (gen (proj (short12 (p.rel b)))) := by
  rw [p.t0,p.s4]
  exact ⟨DoubleRect.turn_proj _,DoubleRect.turn_proj _,proj_iso _,proj_iso _⟩

end Steps

end GLCFoundations.EqualRect
