import GLCNervePrescriptions
import GLCMappingHo
import GLCMappingSSet
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# The homotopy coherent nerve of a locally Kan simplicial category

Complete an arbitrary inner horn using the long Hom extension and the
proper interval maps. The resulting enriched functor restricts to each
prescribed coherent face. This verifies Mathlib's quasicategory condition
for the actual simplicial nerve and in particular for the linear mapping model.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
open scoped Classical
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Assembly
open Corner

variable {C : Type v} [Category.{u} C] [SimplicialCategory C] {n : ℕ}

namespace Horn
variable (P : Horn C n) (g : P.FullMap)
  {x y z : W.{u} n} {m : SimplexCategoryᵒᵖ}

private theorem entire (h : ¬ Proper x y) : x = lo n ∧ y = hi n :=
  ⟨Classical.byContradiction fun e => h (.inl e), Classical.byContradiction fun e => h (.inr e)⟩

def maps (x y : W.{u} n) : paths x y ⟶ P.target x y :=
  if h : Proper x y then P.short h else
    eqToHom (congrArg₂ paths (entire h).1 (entire h).2) ≫ g ≫
      eqToHom (congrArg₂ P.target (entire h).1.symm (entire h).2.symm)

theorem maps_long : P.maps g (lo n) (hi n) = g := by
  unfold maps
  rw [dif_neg (show ¬ Proper (lo.{u} n) (hi n) from fun h => h.elim (· rfl) (· rfl))]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem maps_proper (h : Proper x y) : P.maps g x y = P.short h := dif_pos h

theorem maps_id (x : W.{u} n) :
    eId SSet (pt x) ≫ P.maps g x x = eId SSet (P.obj x) := by
  have h : Proper x x := by
    by_cases hx : x = lo n
    · exact .inr (hx ▸ (P.k.property.1.trans P.k.property.2).ne)
    · exact .inl hx
  rw [P.maps_proper g h, P.short_id]

variable (hg : P.Extends g)
include hg

theorem maps_known (a : (paths x y).obj m) (ha : P.Known a) :
    (P.maps g x y).app m a = P.read a ha := by
  by_cases h : Proper x y
  · rw [P.maps_proper g h]
    rfl
  · obtain ⟨rfl,rfl⟩ := entire h
    rw [P.maps_long]
    exact P.long_known g hg a ha

private theorem maps_strict (a : (paths x y).obj m) (b : (paths y z).obj m)
    (h : x < y) (h' : y < z) :
    (P.maps g x z).app m (union a b) =
      P.mul ((P.maps g x y).app m a) ((P.maps g y z).app m b) := by
  have h₁ : Proper x y := .inr (h'.trans_le (show z.down ≤ Fin.last _ from Fin.le_last _)).ne
  have h₂ : Proper y z := .inl ((show lo n ≤ x from Fin.zero_le x.down).trans_lt h).ne'
  rw [P.maps_proper g h₁, P.maps_proper g h₂]
  by_cases hp : Proper x z
  · rw [P.maps_proper g hp]
    exact P.read_comp a b (P.known_of_proper h₁ _) (P.known_of_proper h₂ _)
      (P.known_of_proper hp _)
  · obtain ⟨rfl,rfl⟩ := entire hp
    rw [P.maps_long]
    exact congrFun (NatTrans.congr_app (hg (.inl ⟨y,h,h'⟩)) m) (a,b)

/-- The enriched functor on the full thickening. Composition on proper
intervals comes from a retained face. Composition across the long interval
is the upper-face condition on the extension. -/
def assemble : (SimplicialNerve C) _⦋n+2⦌ where
  obj := P.obj
  map := P.maps g
  map_id := P.maps_id g
  map_comp i j k := by
    apply NatTrans.ext
    funext m a
    exact comp_of_strict (J := W.{u} n) P.obj (P.maps g) (P.maps_id g) i j k m a.1 a.2
      (P.maps_strict g hg a.1 a.2)

omit hg in
private theorem map_ext {J : Type u} [LinearOrder J]
    (U V : EnrichedFunctor SSet.{u} (SimplicialThickening J) C)
    (ho : ∀ x, U.obj x = V.obj x)
    (hm : ∀ x y m a, HEq ((U.map x y).app m a) ((V.map x y).app m a)) : U = V := by
  refine EnrichedFunctor.ext _ ho (fun x y => ?_)
  have aux {S T D : SSet.{u}} (e : S = T) (a : D ⟶ S) (b : D ⟶ T)
      (h : ∀ m z, HEq (a.app m z) (b.app m z)) :
      a ≫ eqToHom e = b := by
    subst T
    rw [eqToHom_refl,Category.comp_id]
    apply NatTrans.ext
    funext m z
    exact eq_of_heq (h m z)
  exact aux _ _ _ (hm x y)

private theorem restrict {J : Type u} [LinearOrder J] (ρ : J →o W.{u} n)
    {φ} (hv : P.Valid φ) (hf : ∀ i, φ (ρ i) = ρ i) :
    EnrichedFunctor.comp SSet (SimplicialThickening.functor ρ) (P.assemble g hg) =
    EnrichedFunctor.comp SSet (SimplicialThickening.functor ρ) (P.eval φ hv) := by
  apply map_ext
  · intro i
    exact (P.eval_obj hv (hf i)).symm
  · intro i j m a
    let b : (paths (ρ i) (ρ j)).obj m := ((SimplicialThickening.functor ρ).map i j).app m a
    have hb : Fixes φ b := by
      rintro l _ ⟨t,_,rfl⟩
      exact hf t
    have known : P.Known b := ⟨φ,hv,hb⟩
    exact (heq_of_eq (P.maps_known g hg b known)).trans (P.read_eval b known hv hb)

/-- Equality of enriched functors on every retained face. -/
theorem assemble_face (j : Fin (n+3)) (hj : j ≠ P.k.val.down) :
    (SimplicialNerve C).δ j (P.assemble g hg) =
      P.a.app _ (SSet.horn.face P.k.val.down j hj) := by
  have hn : ULift.up j ≠ P.k.val := fun e => hj (congrArg ULift.down e)
  obtain ⟨φ,hφ,hf⟩ := retract {x : W.{u} n | x ≠ ULift.up j} ⟨_,hn.symm⟩
  have hv : P.Valid φ := ⟨_,hn,hφ⟩
  refine Eq.trans ?_ (P.eval_face j hj hv hf)
  exact P.restrict g hg (SimplexCategory.δ j).toOrderHom.uliftMap hv
    (fun i => hf _ (fun e => Fin.succAbove_ne j i.down (congrArg ULift.down e)))

end Horn

/-- For the given horn only the mapping space from its first to its
last object needs the Kan property. -/
theorem fill (P : Horn C n) [SSet.KanComplex (P.target (lo n) (hi n))] :
    ∃ t : (SimplicialNerve C) _⦋n+2⦌, ∀ j (hj : j ≠ P.k.val.down),
      (SimplicialNerve C).δ j t = P.a.app _ (SSet.horn.face P.k.val.down j hj) := by
  obtain ⟨g,hg⟩ := P.extend_long
  exact ⟨P.assemble g hg,P.assemble_face g hg⟩

end GLCFoundations.CoherentNerve.Assembly

namespace GLCFoundations
open CoherentNerve.Assembly

/-- Mathlib's homotopy coherent nerve of any locally Kan simplicial
category is a quasicategory. -/
theorem simplicialNerve_quasicategory {C : Type v} [Category.{u} C] [SimplicialCategory C]
    (kan : ∀ X Y : C, SSet.KanComplex (sHom X Y)) :
    SSet.Quasicategory (SimplicialNerve C) := by
  apply SSet.quasicategory_of_filler
  intro n i a h₀ hₙ
  let P : Horn C n := ⟨⟨ULift.up i,h₀,hₙ⟩,a⟩
  haveI : SSet.KanComplex (P.target (lo n) (hi n)) := kan _ _
  exact fill P

/-- The coherent nerve of the linear mapping complexes satisfies
the full inner horn condition. -/
theorem mappingNerve_quasicategory {A : Type v} [Category.{u} A] [Preadditive A]
    (k : Type u) [Field k] [Linear k A] :
    SSet.Quasicategory (mappingNerve (A := A) k) := by
  letI := mappingSimplicialCategory (A := A) k
  exact simplicialNerve_quasicategory (C := CochainComplex A ℤ)
    (mappingSimplicialCategory_kan k)

end GLCFoundations
