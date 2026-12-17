import GLCFlagSlice
import GLCFlagLift
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

open FieldStages (leg)
open PerfectNerve (Good)
variable {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)

theorem spread_congr (c : Cocone D) (x : ConeData (one c.pt) n) (y : Bridge.Cell a c.pt)
    (h : x.tip = a) (e : Cocones.read x = y.val) :
    spread c x = build (via c y.read) := by
  subst a
  have l : singleCell x = y := Bridge.Cell.ext e
  unfold spread
  rw [l]

theorem factor (x : Data (stages F A) n) :
    Flat (view x) ↔ ∃ y, spread (into F A) y = x := by
  constructor
  · intro h
    obtain ⟨w,e⟩ := (flat_iff F A _).mp h
    refine ⟨singlePack w.build,?_⟩
    rw [spread_congr (into F A) _ w.build (packed_tip _) (packed _),Bridge.Port.build_read,e,build_view]
  rintro ⟨y,rfl⟩
  unfold spread
  rw [view_build]
  exact flat_via _ _

theorem spread_inj : Function.Injective (spread (into F A) (n := n)) := by
  intro x y h
  apply read_inj
  have l : ∀ {a b : nerve.{u} _⦋n⦌} (w : Bridge.Cell a (union F A)) (z : Bridge.Cell b (union F A)),
      build (via (into F A) w.read) = build (via (into F A) z.read) → w.val = z.val := by
    intro a b w z e
    have g : a = b := congrArg ConeData.tip e
    subst b
    have m := congrArg encode e
    change Sigma.mk a (view (build _)) = Sigma.mk a (view (build _)) at m
    rw [view_build,view_build] at m
    exact congrArg Bridge.Cell.val (Bridge.Cell.injective
      (via_inj F A (eq_of_heq (Sigma.mk.inj m).2)))
  exact l (singleCell x) (singleCell y) h

/-- All cells in the genuine cocone category with constant stage flags.
This condition is imposed on whole cells, including higher tracks. -/
def strictPart : (under (diagram (stages F A))).Subcomplex where
  obj _ := {x | Flat (view x)}
  map θ := by
    intro x h
    obtain ⟨y,rfl⟩ := (factor F A _).mp h
    exact (factor F A _).mpr ⟨_,spread_pull _ y (arr θ.unop)⟩

def equivalence (n : ℕ) : ConeData (one (union F A)) n ≃ (strictPart F A).toSSet _⦋n⦌ :=
  Equiv.ofBijective (fun x => ⟨spread (into F A) x,(factor F A _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ e => spread_inj F A (congrArg Subtype.val e),
      fun x => by
        obtain ⟨y,e⟩ := (factor F A x.val).mp x.property
        exact ⟨y,Subtype.ext e⟩⟩

def sliceIso : under (one (union F A)) ≅ (strictPart F A).toSSet :=
  NatIso.ofComponents (fun t => Equiv.toIso (equivalence F A t.unop.len)) (by
    intro s t θ
    funext x
    exact Subtype.ext (spread_pull (into F A) x (arr θ.unop)))

abbrev canonical := (sliceIso F A).hom.app _ (lastCone _)

theorem initial_strict : Span.Under.RightInitial (X := (strictPart F A).toSSet) (canonical F A) := by
  letI := Spaces.quasicategory.{u}
  exact (Cones.initial_iff (sliceIso F A) (lastCone _)).mp (simplex_colimit _)

end GLCFoundations.Spaces.Subsets
