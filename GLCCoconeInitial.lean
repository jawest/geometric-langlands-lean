import GLCCoconeSweep
import GLCCospanLeft
import GLCSpanHoInitial

/-! # Every coherent simplex diagram has the last vertex as a colimit

The contraction acts on right simplices in the full cocone simplicial set.
At time zero the slide retains only the prescribed tip of a right simplex.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open MonoidalCategory
open Right (initial tip extend)
open PathExtension EndpointPath
variable {d : Δ[p] ⟶ S} {y : (under d) _⦋0⦌}

abbrev out (d : Δ[p] ⟶ S) (y : (under d) _⦋0⦌) :=
  Right.space (S := under d) (lastCone d) y

def move (x : (out d y) _⦋n⦌) (b : Time n) : (out d y) _⦋n⦌ := by
  refine ⟨sweep (clock b) (d := d) x.val,?_,?_⟩
  · have e : ConeData.pull (initial n) (d := d) x.val =
        (under d).map (down n).op (lastCone d) := x.property.1
    change ConeData.pull (initial n) (sweep _ _) = _
    rw [sweep_pull,clock_initial,e,sweep_fixed]; rfl
  have e : ConeData.pull (tip n) (d := d) x.val = y := x.property.2
  change ConeData.pull (tip n) (sweep _ _) = _
  rw [sweep_pull,clock_tip,sweep_end,e]

def centerAt (d : Δ[p] ⟶ S) (y : (under d) _⦋0⦌) (n : ℕ) : (out d y) _⦋n⦌ := by
  refine ⟨sweep (clock (instant n 0)) (d := d) ((under d).map (down (n+1)).op y),?_,?_⟩
  · change ConeData.pull (initial n) (sweep _ _) = _
    rw [sweep_pull,clock_initial,sweep_start]; rfl
  change ConeData.pull (tip n) (sweep _ _) = _
  rw [sweep_pull,clock_tip,sweep_end]
  change (under d).map (tip n).op ((under d).map (down (n+1)).op y) = y
  have e : tip n ≫ down (n+1) = 𝟙 _ := by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,e,op_id,FunctorToTypes.map_id_apply]

theorem move_zero (x : (out d y) _⦋n⦌) : move x (instant n 0) = centerAt d y n := by
  apply Subtype.ext
  have e : ConeData.pull (tip n) (d := d) x.val = y := x.property.2
  change sweep (clock (instant n 0)) (d := d) x.val = _
  rw [sweep_erase,e]
  rfl

theorem move_one (x : (out d y) _⦋n⦌) : move x (instant n 1) = x := by
  apply Subtype.ext
  change sweep (clock (instant n 1)) (d := d) x.val = _
  rw [clock_end,sweep_end]

theorem move_pull (x : (out d y) _⦋n⦌) (b : Time n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (out d y).map f.op (move x b) = move ((out d y).map f.op x) (f ≫ b) := by
  apply Subtype.ext
  change ConeData.pull (extend f) (sweep (clock b) (d := d) x.val) = _
  rw [sweep_pull,clock_extend]; rfl

def cylinder (d : Δ[p] ⟶ S) (y : (under d) _⦋0⦌) :
    out d y ⊗ I ⟶ out d y where
  app t z := move (n := t.unop.len) (d := d) (y := y) z.1 z.2.down
  naturality r t θ := by
    funext z
    exact (move_pull (d := d) (y := y) (n := r.unop.len) z.1 z.2.down (arr θ.unop)).symm

def center (d : Δ[p] ⟶ S) (y : (under d) _⦋0⦌) : 𝟙_ SSet.{u} ⟶ out d y where
  app t _ := centerAt d y t.unop.len
  naturality r t θ := by
    funext _
    let x := centerAt d y r.unop.len
    have h := move_pull x (instant r.unop.len 0) (arr θ.unop)
    rw [move_zero,show arr θ.unop ≫ instant r.unop.len 0 = instant t.unop.len 0 from rfl,
      move_zero] at h
    exact h.symm

theorem out_contractible (d : Δ[p] ⟶ S) (y : (under d) _⦋0⦌) :
    Reflection.contracts (out d y) := by
  refine ⟨center d y,cylinder d y,?_,?_⟩
  · apply NatTrans.ext
    funext t x
    exact move_zero (d := d) (y := y) (n := t.unop.len) x
  apply NatTrans.ext
  funext t x
  exact move_one (d := d) (y := y) (n := t.unop.len) x

/-- The project mapping-space criterion for a colimit cocone. -/
def IsColimitVertex (d : K ⟶ S) (x : (under d) _⦋0⦌) : Prop :=
  Span.Under.RightInitial x

theorem simplex_colimit [SSet.Quasicategory S] (d : Δ[p] ⟶ S) :
    IsColimitVertex d (lastCone d) :=
  ⟨simplex_quasi d,out_contractible d⟩

end GLCFoundations.CoherentNerve.Cocones
