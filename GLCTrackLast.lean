import GLCEnvelopeCovers
import GLCAssembleContract

/-! Restrict the full fixed-apex fiber to the last vertex.
The parameter block is reversed throughout, as for Span.fixedOpp. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open PathExtension EndpointPath
variable {S K E D : SSet.{u}} {p n m : ℕ}

open FiniteSubcomplex.Envelope

def finalPt (p : ℕ) : Δ[0] ⟶ Δ[p] :=
  SSet.stdSimplex.map (SimplexCategory.const _ _ (Fin.last p))

private theorem eval_ext {t : SimplexCategoryᵒᵖ} {x y : (Δ[p] : SSet.{u}).obj t}
    (h : ∀ i, x.down.toOrderHom i = y.down.toOrderHom i) : x = y := by
  apply ULift.ext
  exact (show ∀ a b : t.unop ⟶ ⦋p⦌, (∀ i, a.toOrderHom i = b.toOrderHom i) → a = b from
    by intro a b h; ext i : 3; exact h i) _ _ h

private def runToLast (p : ℕ) : reverse Δ[p] ⊗ I ⟶ reverse (Δ[p] : SSet.{u}) where
  app t a := SSet.stdSimplex.objMk ⟨fun i =>
    if a.2.down.toOrderHom i.rev = 1 then a.1.down.toOrderHom i else Fin.last p, by
      intro i j h
      dsimp only
      split <;> split
      · exact a.1.down.toOrderHom.monotone h
      · exact Fin.le_last _
      · rename_i u v
        exact (u (le_antisymm (Fin.le_last _) (v.ge.trans (a.2.down.toOrderHom.monotone (Fin.rev_le_rev.mpr h))))).elim
      exact le_rfl⟩
  naturality := by
    intro t s θ
    funext a
    apply eval_ext
    intro i
    change (if a.2.down.toOrderHom (θ.unop.toOrderHom i.rev) = 1 then a.1.down.toOrderHom (θ.unop.toOrderHom i.rev).rev else Fin.last p) =
      (if a.2.down.toOrderHom (θ.unop.toOrderHom i.rev).rev.rev = 1 then a.1.down.toOrderHom (θ.unop.toOrderHom i.rev).rev else Fin.last p)
    rw [Fin.rev_rev]

def terminalClosure (p : ℕ) : Closure (finalPt.{u} p) where
  r := SSet.stdSimplex.map (SimplexCategory.const _ _ 0)
  back := by
    apply NatTrans.ext
    funext t x
    apply eval_ext
    intro i
    exact Subsingleton.elim (α:=Fin 1) _ _
  sweep := runToLast p
  first _ _ := rfl
  last t z := eval_ext (t:=t) (fun _ => rfl)
  fixed := by
    intro t z i
    apply eval_ext
    intro j
    change (if i.down.toOrderHom j.rev = 1 then Fin.last p else Fin.last p) = _
    rw [ite_self]; rfl

abbrev fixedAt (d : K ⟶ S) (U : S _⦋0⦌) :=
  (Cylinder.fiber (target d) U : SSet)

variable (d : Δ[p] ⟶ S) (U : S _⦋0⦌)

def trim : fixedAt d U ⟶ fixedAt (finalPt p ≫ d) U where
  app _ x := ⟨(Cocones.restrict (finalPt p) (d:=d) rfl).app _ x.val,x.property⟩
  naturality _ _ _ := rfl

theorem trim_covers [SSet.Quasicategory S] : Covers (trim d U) := by
  have h := FiniteSubcomplex.Envelope.covers (c:=d) (terminalClosure p) rfl
  constructor
  · intro x
    obtain ⟨a,e⟩ := h.point x.val
    have z := congrArg ((target (finalPt p ≫ d)).app _) e
    exact ⟨⟨a,z.trans x.property⟩,Subtype.ext e⟩
  intro n b x e
  obtain ⟨a,hb,v⟩ := h.lift (b.map (Cylinder.fiber (target d) U).ι) x.val
    (fun j => congrArg Subtype.val (e j))
  have z := congrArg ((target (finalPt p ≫ d)).app _) v
  exact ⟨⟨a,z.trans x.property⟩,fun j => Subtype.ext (hb j),Subtype.ext v⟩

theorem reverse_covers {f : E ⟶ D} (h : Covers f) : Covers (Cones.revMap f) := by
  refine ⟨h.point,?_⟩
  intro n b y e
  let v : Shell E n := {
    face j := b.face j.rev
    compat := by
      cases n with
      | zero => trivial
      | succ n =>
        intro i j hij
        have q := b.compat j.rev i.rev (Fin.rev_le_rev.mpr hij)
        rw [Reflection.reverse_face,Reflection.reverse_face,Fin.rev_rev,Fin.rev_rev] at q
        simp only [Fin.rev_castSucc,Fin.rev_succ]
        exact q.symm }
  have matchV : (v.map f).Matches y := by
    intro j
    have q := e j.rev
    rw [Reflection.reverse_face,Fin.rev_rev] at q
    exact q
  obtain ⟨x,s,t⟩ := h.lift v y matchV
  refine ⟨x,fun j => ?_,t⟩
  rw [Reflection.reverse_face]
  simpa only [v,Fin.rev_rev] using s j.rev

end GLCFoundations.FilteredField.CoherentThree.Slice
