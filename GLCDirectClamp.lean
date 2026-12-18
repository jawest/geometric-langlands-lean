import GLCDirectDecode

/-! At a label already present at l, the modified stage string agrees with
the original string from l onwards. Precomposition by max(l,−) leaves
the flag unchanged. This also handles strings with repeated vertices. -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]

open Sums (atPt Cell Port onTail tail_pad bumped)
open CoherentNerve.Span (same_val direct clock stem_unique stem bit)
open EndpointPath (I)
open Telescope (start)
open Spaces.Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate frontPt zero drop single)
variable {J : Type u} {D : Finset J ⥤ Ch k} {F : J → Ch k}
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z : Ch k} {P Q : SSet.{u}}
variable {b d : Data D 0}

open scoped ZeroObject
open Sums (inj merge merge_pre)
open Spaces.Subsets.Resolution (bar Token Rel gen_surj tok_eq climb)
open Spaces (maps)
open scoped Spaces
open MonoidalClosed (curry uncurry uncurry_eq uncurry_natural_left uncurry_curry uncurry_injective)
open Spaces.Subsets.Resolution (ev_curry nat)
open FiniteSupport (inc)

def clamp (l : V.{u} p) : ⦋p⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => max l.down x,fun _ _ h => max_le_max le_rfl h⟩

theorem fixed (u : (Right.leg l).obj t) (r) (z : V.{u} p) (h : old z ∈ (u.obj r).I) :
    act (clamp l) z = z := by
  have e : l.down ≤ z.down := Fin.castSucc_le_castSucc_iff.mp ((u.obj r).left_le _ h)
  exact ULift.ext _ _ (max_eq_right e)

def evaluate (w : Tracks (sums F) Y P) (s : Word J p) (l : V.{u} p)
    (a : J) (h : a ∈ s.obj l.down) (u : (Right.leg l).obj t) (v : P.obj t) :=
  (Sums.pre (FieldStages.leg F (s.obj l.down) ⟨a,h⟩) Y).app t ((w.run s l).app t (u,v))

theorem evaluate_pull (w : Tracks (sums F) Y P) (s : Word J p)
    {b : Word J p} (e : b = res s (clamp l)) (c : act (clamp l) l = l')
    (a : J) {h : a ∈ b.obj l.down} {g : a ∈ s.obj l'.down}
    (u : (Right.leg l).obj t) (y : (Right.leg l').obj t)
    (d : ∀ r x, old x ∈ (y.obj r).I ↔ ∃ z, old z ∈ (u.obj r).I ∧ act (clamp l) z = x)
    (v : P.obj t) :
    evaluate w b l a h u v = evaluate w s l' a g y v := by
  subst b l'
  have m : y = send (clamp l) u := by
    apply Prism.has_ext (m := t.unop.len)
    intro k z
    exact (d k.down z).trans (Spaces.Subsets.send_old _ u k.down z).symm
  subst y
  rw [evaluate,evaluate,w.pull]
  rfl

theorem value_existing (w : Tracks (sums F) Y P) (s : Word J p) (u : (Right.leg l).obj t)
    (v : P.obj t) (a : J) (h : a ∈ s.obj l.down) :
    value w a (seed F s l u) v = evaluate w s l a h u v := by
  have e : res s (clamp l) = res (adjoin a s) (clamp l) := by
    apply ComposableArrows.ext _ (fun _ _ => Subsingleton.elim _ _)
    intro i
    change s.obj (max l.down i) = s.obj (max l.down i) ⊔ {a}
    apply (sup_eq_left.mpr _).symm
    exact Finset.singleton_subset_iff.mpr ((show s.obj l.down ≤ s.obj (max l.down i) from
      leOfHom (s.map (homOfLE (le_max_left _ _)))) h)
  have c : act (clamp l) l = l := fixed u 0 l (u.obj 0).left
  have d : ∀ r x, old x ∈ (u.obj r).I ↔ ∃ z, old z ∈ (u.obj r).I ∧ act (clamp l) z = x := by
    intro r x
    refine ⟨fun g => ⟨x,g,fixed u r x g⟩,?_⟩
    rintro ⟨z,g,rfl⟩
    rw [fixed u r z g]
    exact g
  have k : a ∈ (res s (clamp l)).obj l.down := by
    change a ∈ s.obj (act (clamp l) l).down
    rw [c]; exact h
  exact (evaluate_pull w (adjoin a s) e c a (h := k) (g := (chooseAt a s l).property)
    u u d v).symm.trans (evaluate_pull w s rfl c a (h := k) (g := h) u u d v)

end GLCFoundations.FieldStages.Weights.Direct
