import GLCSupportPerfect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

/-- The augmented diagram uses a new formal top, even when J is finite. -/
abbrev topObj : WithTop (Finset J) → Ch k :=
  WithTop.recTopCoe (∐ F) (diagram F).obj

def topMap {s t : WithTop (Finset J)} (h : s ≤ t) : topObj F s ⟶ topObj F t := by
  induction s using WithTop.recTopCoe <;> induction t using WithTop.recTopCoe
  · exact 𝟙 _
  · exact ((WithTop.not_top_le_coe _) h).elim
  · exact inc F _
  · exact (diagram F).map (homOfLE (WithTop.coe_le_coe.mp h))

def augmented : WithTop (Finset J) ⥤ Ch k where
  obj := topObj F
  map f := topMap F (leOfHom f)
  map_id i := by
    induction i using WithTop.recTopCoe with
    | top => rfl
    | coe s => exact (diagram F).map_id s
  map_comp {i j l} f g := by
    induction i using WithTop.recTopCoe <;> induction j using WithTop.recTopCoe <;>
      induction l using WithTop.recTopCoe
    · exact (id_comp _).symm
    · exact ((WithTop.not_top_le_coe _) (leOfHom g)).elim
    · exact ((WithTop.not_top_le_coe _) (leOfHom f)).elim
    · exact ((WithTop.not_top_le_coe _) (leOfHom f)).elim
    · exact (comp_id _).symm
    · exact ((WithTop.not_top_le_coe _) (leOfHom g)).elim
    · exact ((coc F).w (homOfLE (WithTop.coe_le_coe.mp (leOfHom f)))).symm
    · exact (diagram F).map_comp (homOfLE (WithTop.coe_le_coe.mp (leOfHom f)))
        (homOfLE (WithTop.coe_le_coe.mp (leOfHom g)))

variable {n m : ℕ}

def append (a : ComposableArrows (Finset J) n) :
    ComposableArrows (WithTop (Finset J)) (0+n+1) where
  obj i := if h : i.val < n+1 then ↑(a.obj ⟨i.val,h⟩) else ⊤
  map {i j} f := homOfLE (by
    have h : i.val ≤ j.val := leOfHom f
    by_cases e : j.val < n+1
    · rw [dif_pos e,dif_pos (lt_of_le_of_lt h e)]
      exact WithTop.coe_le_coe.mpr (leOfHom (a.map (homOfLE
        (show (⟨i.val,lt_of_le_of_lt h e⟩ : Idx n) ≤ ⟨j.val,e⟩ from h))))
    rw [dif_neg e]
    exact le_top)

theorem append_front (a : ComposableArrows (Finset J) n) (i : Idx n) :
    (append a).obj (val (front n 0) i) = ↑(a.obj i) := dif_pos i.isLt

theorem append_back (a : ComposableArrows (Finset J) n) (j : Idx 0) :
    (append a).obj (val (back n 0) j) = ⊤ :=
  dif_neg (show ¬ n+1+j.val < n+1 from by omega)

theorem append_pull (a : ComposableArrows (Finset J) n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    append ((nerve (Finset J)).map f.op a) =
      (nerve (WithTop (Finset J))).map (both f (𝟙 ⦋0⦌)).op (append a) := by
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  change _ = (append a).obj (val (both f (𝟙 ⦋0⦌)) i)
  rcases blocks (p := m) (n := 0) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [both_front,append_front]
    exact append_front ((nerve (Finset J)).map f.op a) j
  rw [both_back,append_back]
  exact append_back ((nerve (Finset J)).map f.op a) j

end GLCFoundations.FieldStages.Weights.FiniteSupport
