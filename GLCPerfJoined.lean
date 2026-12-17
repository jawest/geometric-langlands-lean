import GLCPerfMaps

/-! # A full embedding induces a full embedding on the categories of cocones -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open CoherentNerve.Right (arr)
variable {n m : ℕ} {X Y Z : SSet.{u}} {p : X ⟶ Y}

variable (p : X ⟶ Y) (f g : X _⦋1⦌)

def post : under f g ⟶ under (p.app _ f) (p.app _ g) where
  app t x := {
    left := p.app _ x.left
    right := p.app _ x.right
    front := by rw [← FunctorToTypes.naturality,x.front]
    other := by rw [← FunctorToTypes.naturality,x.other]
    shared := by rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality,x.shared] }
  naturality _ _ θ := by
    funext x
    exact Joined.ext (FunctorToTypes.naturality _ _ p (shift (shift (arr θ.unop))).op x.left)
      (FunctorToTypes.naturality _ _ p (shift (shift (arr θ.unop))).op x.right)

def pre : Reflection.over f g ⟶ Reflection.over (p.app _ f) (p.app _ g) :=
  Cones.revMap (post (Cones.revMap p) f g)

variable {p f g}

namespace Emb
variable (h : Emb p)

include h in
theorem wing (z : Y _⦋n+2⦌) (front : Y.map (base n).op z = p.app _ f)
    (e : ∀ i : Fin (n+1), ∃ x : X _⦋2⦌,
      p.app _ x = Y.map (shift (shift (pt i))).op z) :
    ∃ a : X _⦋n+2⦌, p.app _ a = z := by
  apply h.lift
  have l (i : Fin 2) : ∃ a, p.app _ a = atV z ((base n).toOrderHom i) := by
    rw [← point_map z (base n) i,front,point_nat]
    exact ⟨_,rfl⟩
  intro j
  cases j using Fin.cases with
  | zero => exact l 0
  | succ j =>
    cases j using Fin.cases with
    | zero => exact l 1
    | succ j =>
      obtain ⟨a,t⟩ := e j
      refine ⟨atV a 2,(point_nat a 2).symm.trans ?_⟩
      rw [t,point_map]
      rfl

include h in
theorem post_emb (f g : X _⦋1⦌) : Emb (post p f g) where
  inj e := Joined.ext (h.inj (congrArg Joined.left e)) (h.inj (congrArg Joined.right e))
  lift {n} z t := by
    obtain ⟨a,ha⟩ := h.wing z.left z.front (fun i =>
      ⟨(t i).choose.left,congrArg Joined.left (t i).choose_spec⟩)
    obtain ⟨b,hb⟩ := h.wing z.right z.other (fun i =>
      ⟨(t i).choose.right,congrArg Joined.right (t i).choose_spec⟩)
    refine ⟨⟨a,b,h.inj ?_,h.inj ?_,h.inj ?_⟩,Joined.ext ha hb⟩
    · rw [FunctorToTypes.naturality,ha,z.front]
    · rw [FunctorToTypes.naturality,hb,z.other]
    rw [FunctorToTypes.naturality,FunctorToTypes.naturality,ha,hb,z.shared]

include h in
theorem pre_emb (f g : X _⦋1⦌) : Emb (pre p f g) :=
  (h.opposite.post_emb f g).opposite

end Emb
end GLCFoundations.PerfectNerve
