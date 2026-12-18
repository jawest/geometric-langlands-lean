import GLCWindowTracks
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

/-- The lifting can simultaneously retain arbitrary finitely many
indexing simplices of different dimensions, hence all their faces. -/
theorem with_flags [IsFiltered J] (c : Comparison D) (i : ℤ)
    (x : (apex c.source).homology i) {L : Type} [Fintype L] (dims : L → ℕ)
    (z : ∀ j, (shape J) _⦋dims j⦌) :
    ∃ r : Bounds J, c.carried (part r) i x ∧ ∀ j, z j ∈ (part r).obj _ := by
  choose w h using fun j => exhaust (op ⦋dims j⦌) (z j)
  obtain ⟨r,e,a⟩ := above c i x (Finset.univ.sup w)
  exact ⟨r,a,fun j => increasing ((Finset.le_sup (f := w) (Finset.mem_univ j)).trans e) _ (h j)⟩

namespace Example
open Square.Rational (N C side_faces coefficient coefficient_eq)
open FiberCone.Cospan (line z)
open CochainComplex
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem (Shape e distinct)
open Filter
local notation "tri" => Square.Rational.side

attribute [local instance] Test.filtered
open Test (P send lost kept)

theorem flag_missing : interval e ∉ (part before).obj (op ⦋1⦌) := by
  intro h
  have r : label e ∈ before.2 := h.2 0 1 (homOfLE (by decide))
  rw [before,Finset.mem_singleton] at r
  cases r

abbrev double : (shape Shape) _⦋2⦌ := ULift.up (ComposableArrows.mk₂ e e)

/-- A nonzero class, carried with both parallel arrows and their
equalization triangle present in the same finite window. -/
theorem survives_in_window (c : Comparison P) :
    ∃ x : (apex c.source).homology 0, x ≠ 0 ∧
      (homologyMap c.map 0).hom x = send.hom kept ∧
      ∃ r : Bounds Shape, c.carried (part r) 0 x ∧ interval e ∈ (part r).obj _ ∧
        interval (𝟙 Shape.star) ∈ (part r).obj _ ∧ double ∈ (part r).obj _ := by
  obtain ⟨x,h⟩ := c.onto 0 (send.hom kept)
  obtain ⟨l,p⟩ := exhaust _ (interval e)
  obtain ⟨m,q⟩ := exhaust _ (interval (𝟙 Shape.star))
  obtain ⟨n,v⟩ := exhaust _ double
  obtain ⟨r,t,g⟩ := above c 0 x ((l ⊔ m) ⊔ n)
  refine ⟨x,?_,h,r,g,increasing ((le_sup_left.trans le_sup_left).trans t) _ p,
    increasing ((le_sup_right.trans le_sup_left).trans t) _ q,
    increasing (le_sup_right.trans t) _ v⟩
  intro u
  rw [u,map_zero] at h
  exact Test.survives h.symm

theorem separate {r s : ℚ} (h : tri r = tri s) : r = s := by
  have aux {x y : N _⦋2⦌} (a : x = y) :
      HEq (trianglePath (C := SquareTotal.Ch ℚ) x) (trianglePath (C := SquareTotal.Ch ℚ) y) := by
    subst y; rfl
  have v : Square.Rational.actualPath r = Square.Rational.actualPath s := eq_of_heq (aux h)
  have e : coefficient r = coefficient s := by
    unfold coefficient
    rw [v]
  rwa [coefficient_eq,coefficient_eq] at e

theorem changed : tri 1 ≠ tri (-1) := fun h =>
  (by decide : (1 : ℚ) ≠ -1) (separate h)

set_option maxHeartbeats 500000 in
theorem regression :
    e ≠ 𝟙 Shape.star ∧ e ≫ e = 𝟙 Shape.star ≫ e ∧
    (homologyMap (P.map (𝟙 Shape.star)) 0).hom lost ≠
      (homologyMap (P.map e) 0).hom lost ∧
    send.hom lost = 0 ∧ send.hom kept ≠ 0 ∧
    IsColimitVertex (nerveDiagram P) (canonical P) ∧
    (∀ i : Fin 3, N.δ i (film.val before) = N.δ i film.simplex) ∧
    film.val before ≠ film.simplex ∧ film.simplex = tri (-1) ∧
    coefficient 1 = 1 ∧ coefficient (-1) = -1 ∧ film.simplex ∈ N.nonDegenerate 2 := by
  have w : film.val after = film.simplex := (late le_rfl).trans collected.symm
  refine ⟨distinct,rfl,Test.different,Test.killed,Test.survives,coherent_colimit P,
    fun i => (unchanged before after i).trans (congrArg (N.δ i) w),
    ?_,collected,coefficient_eq _,coefficient_eq _,?_⟩
  · exact fun g => changed (early.symm.trans (g.trans collected))
  rw [collected]
  exact Assembly.Layer.Example.genuine ⟨-1,neg_ne_zero.mpr one_ne_zero⟩

end Example

end GLCFoundations.FilteredField.Windows
