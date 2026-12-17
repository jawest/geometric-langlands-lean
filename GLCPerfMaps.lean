import GLCPerfFull

/-! # Full embeddings preserve right mapping spaces and reflect universal vertices -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open CoherentNerve.Right (arr)
variable {n m : ℕ} {X Y Z : SSet.{u}} {p : X ⟶ Y}
namespace Emb
variable (h : Emb p) (x y : X _⦋0⦌)

include h in
theorem onto (n : ℕ) (z : (Right.space (p.app _ x) (p.app _ y)) _⦋n⦌) :
    ∃ w : (Right.space x y) _⦋n⦌,
      (Reflection.onRight p rfl rfl).app _ w = z := by
  obtain ⟨a,ha⟩ := h.lift z.val (by
    intro i
    cases i using Fin.lastCases with
    | last => exact ⟨y,z.property.2.symm⟩
    | cast j =>
      change ∃ b, p.app _ b = atV z.val ((Right.initial n).toOrderHom j)
      erw [← point_map z.val (Right.initial n) j,z.property.1]
      exact ⟨atV (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) j,
        (point_nat (p := p) _ _).symm.trans
          (congrArg (fun u => atV (X := Y) (n := n) u j)
            (FunctorToTypes.naturality _ _ p (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x))⟩)
  refine ⟨⟨a,h.inj ?_,h.inj ?_⟩,Subtype.ext ha⟩
  · rw [FunctorToTypes.naturality,ha,z.property.1,FunctorToTypes.naturality]
  rw [FunctorToTypes.naturality,ha,z.property.2]

include h in
def maps : Right.space x y ≅ Right.space (p.app _ x) (p.app _ y) :=
  NatIso.ofComponents (fun t =>
    (Equiv.ofBijective ((Reflection.onRight p (x := x) (y := y) rfl rfl).app t)
      ⟨fun _ _ e => Subtype.ext (h.inj (congrArg Subtype.val e)), h.onto x y t.unop.len⟩).toIso)
    (fun θ => (Reflection.onRight p (x := x) (y := y) rfl rfl).naturality θ)

include h in
theorem initial (a : RightInitial (p.app _ x)) : RightInitial x := by
  letI := a.1
  exact ⟨InnerLift.source h.inner,fun z => Reflection.contracts_of_iso (h.maps x z) (a.2 _)⟩

include h in
theorem terminal (a : Square.IsFinalVertex (p.app _ x)) : Square.IsFinalVertex x :=
  h.opposite.initial x a

end Emb
end GLCFoundations.PerfectNerve
