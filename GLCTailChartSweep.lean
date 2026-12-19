import GLCTailChartIndex
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

variable {J : Type}

def stop (x : Site J) (i : Fin 2) : Site J := if i = 0 then x else (ray J).obj x.height

theorem end_unique {x y : Site J} {j : Fin 2} (e : j ≠ 0)
    (a b : x ⟶ stop y j) : a = b := by
  apply (cancel_mono (eqToHom (show stop y j = (ray J).obj y.height from if_neg e))).mp
  exact unique _ _

def slide {x y : Site J} (f : x ⟶ y) {i j : Fin 2} (p : i ≤ j) : stop x i ⟶ stop y j :=
  if e : j = 0 then
    eqToHom (if_pos (le_antisymm (p.trans e.le) (Fin.zero_le i))) ≫ f ≫ eqToHom (if_pos e).symm
  else
    up (x := stop x i) (n := y.height) (by
      have a : (stop x i).height = x.height := by unfold stop; split <;> rfl
      rw [a]; exact leOfHom f.2) ≫ eqToHom (if_neg e).symm

theorem still {x y : Site J} (f : x ⟶ y) :
    slide f (le_refl (0 : Fin 2)) = f := by
  unfold slide
  rw [dif_pos rfl]
  exact (id_comp _).trans (comp_id _)

theorem slide_id (x : Site J) (j : Fin 2) :
    slide (𝟙 x) (le_refl j) = 𝟙 _ := by
  by_cases e : j = 0
  · subst j; exact still _
  exact end_unique e _ _

theorem slide_comp {x y z : Site J} (f : x ⟶ y) (g : y ⟶ z) {l m r : Fin 2}
    (p : l ≤ m) (q : m ≤ r) :
    slide (f ≫ g) (p.trans q) = slide f p ≫ slide g q := by
  by_cases e : r = 0
  · have a₁ := le_antisymm (q.trans e.le) (Fin.zero_le _)
    have a₀ := le_antisymm (p.trans a₁.le) (Fin.zero_le _)
    subst r m l
    rw [still,still,still]
  exact end_unique e _ _

def shiftWord {n : ℕ} (a : ComposableArrows (Site J) n)
    (b : EndpointPath.I.{1} _⦋n⦌) : ComposableArrows (Site J) n where
  obj i := stop (a.obj i) (b.down.toOrderHom i)
  map f := slide (a.map f) (b.down.toOrderHom.monotone (leOfHom f))
  map_id i := by rw [CategoryTheory.Functor.map_id]; exact slide_id _ _
  map_comp _ _ := by rw [CategoryTheory.Functor.map_comp]; exact slide_comp _ _ _ _

end GLCFoundations.TailChart
