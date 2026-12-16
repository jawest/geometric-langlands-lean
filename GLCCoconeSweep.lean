import GLCCoconeSlide

/-! # A contraction of simplex cocones and its value on a right simplex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open Right (initial tip extend)

abbrev down (n : ℕ) := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0

/-- Keep the final endpoint at time one. -/
def clock (b : Time n) : Time (n+1) :=
  SimplexCategory.Hom.mk ⟨Fin.lastCases 1 (val b), by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Fin.last_le_iff,Fin.castSucc_lt_last]
    · exact fun _ => Fin.le_last _
    exact fun h => (val b).monotone h⟩

theorem clock_old (b : Time n) (i : Idx n) :
    val (clock b) i.castSucc = val b i := by simp [val,clock]

theorem clock_last (b : Time n) : val (clock b) (Fin.last (n+1)) = 1 := by simp [val,clock]

theorem clock_initial (b : Time n) : initial n ≫ clock b = b := by
  ext i : 3
  exact clock_old b i

theorem clock_tip (b : Time n) : tip n ≫ clock b = instant 0 1 := by
  ext i : 3
  exact clock_last b

theorem clock_end (n : ℕ) : clock (instant n 1) = instant (n+1) 1 := by
  ext i : 3
  induction i using Fin.lastCases
  · exact clock_last _
  exact clock_old _ _

theorem clock_extend (f : ⦋m⦌ ⟶ ⦋n⦌) (b : Time n) :
    extend f ≫ clock b = clock (f ≫ b) := by
  ext i : 3
  change val (clock b) (val (extend f) i) = val (clock (f ≫ b)) i
  induction i using Fin.lastCases with
  | last =>
    rw [show val (extend f) (Fin.last _) = Fin.last _ from Right.extend_tip f]
    exact (clock_last b).trans (clock_last (f ≫ b)).symm
  | cast i =>
    rw [show val (extend f) i.castSucc = (val f i).castSucc from Right.extend_old f i,clock_old,clock_old]; rfl

/-- At time zero no original parameter vertex other than the tip survives. -/
theorem erase (p n : ℕ) :
    slide p (clock (instant n 0)) ≫ both (𝟙 ⦋p⦌) (down (n+1) ≫ tip n) =
      slide p (clock (instant n 0)) := by
  ext i : 3
  change val (both _ _) (val (slide _ _) i) = val (slide _ _) i
  rcases blocks (p := p) (n := n+1) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [slide,cases_front,both_front]; rfl
  rw [slide_back]
  induction i using Fin.lastCases with
  | last =>
    erw [clock_last (instant n 0)]
    rw [if_neg (by decide),both_back]; rfl
  | cast i =>
    rw [clock_old,if_pos (show val (instant n 0) i = 0 from rfl),both_front]; rfl

variable {d : Δ[p] ⟶ S}

/-- The chosen universal cocone repeats the final vertex of the diagram. -/
def lastCone (d : Δ[p] ⟶ S) : (under d) _⦋0⦌ :=
  pack d (n := 0) (S.map (crush p 0).op (SSet.yonedaEquiv d)) (by
    rw [← FunctorToTypes.map_comp_apply,← op_comp,front_crush,op_id,FunctorToTypes.map_id_apply])

theorem lastCone_read (d : Δ[p] ⟶ S) :
    read (n := 0) (d := d) (lastCone d) = S.map (crush p 0).op (SSet.yonedaEquiv d) :=
  read_pack d _ _

theorem lastCone_vertex (d : Δ[p] ⟶ S) :
    (target d).app _ (lastCone d) =
      S.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op (SSet.yonedaEquiv d) := by
  change S.map (back p 0).op (S.map (crush p 0).op _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,back_crush]

def sweep (b : Time n) (x : ConeData d n) : ConeData d n :=
  pack d (n := n) (S.map (slide p b).op (read x)) (by
    rw [← FunctorToTypes.map_comp_apply,← op_comp,front_slide,read_base])

theorem read_sweep (b : Time n) (x : ConeData d n) :
    read (sweep b x) = S.map (slide p b).op (read x) := read_pack d _ _

theorem sweep_pull (b : Time n) (x : ConeData d n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (sweep b x).pull f = sweep (f ≫ b) (x.pull f) := by
  apply read_inj
  rw [read_pull,read_sweep,read_sweep,read_pull,← FunctorToTypes.map_comp_apply,
    ← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,slide_natural]

theorem sweep_end (x : ConeData d n) : sweep (instant n 1) x = x := by
  apply read_inj
  rw [read_sweep,slide_end,op_id,FunctorToTypes.map_id_apply]

theorem sweep_start (x : ConeData d n) :
    sweep (instant n 0) x = (under d).map (down n).op (lastCone d) := by
  apply read_inj
  change _ = read (ConeData.pull (down n) (d := d) (lastCone d))
  rw [read_sweep,slide_start,op_comp,FunctorToTypes.map_comp_apply,read_base,read_pull,
    lastCone_read,← FunctorToTypes.map_comp_apply,← op_comp,both_crush]

theorem sweep_fixed (b : Time n) (d : Δ[p] ⟶ S) :
    sweep b ((under d).map (down n).op (lastCone d)) =
      (under d).map (down n).op (lastCone d) := by
  apply read_inj
  change read (sweep b (ConeData.pull (down n) (d := d) (lastCone d))) =
    read (ConeData.pull (down n) (d := d) (lastCone d))
  rw [read_sweep,read_pull,lastCone_read,← FunctorToTypes.map_comp_apply (f := (crush p 0).op),← op_comp,both_crush,
    ← FunctorToTypes.map_comp_apply,← op_comp,slide_crush]

theorem sweep_erase (x : ConeData d (n+1)) :
    sweep (clock (instant n 0)) x =
      sweep (clock (instant n 0)) ((x.pull (tip n)).pull (down (n+1))) := by
  apply read_inj
  rw [read_sweep,read_sweep,read_pull,read_pull,← FunctorToTypes.map_comp_apply
      (f := (both (𝟙 ⦋p⦌) (tip n)).op),← op_comp,both_comp,Category.id_comp,
    ← FunctorToTypes.map_comp_apply,← op_comp,erase]

end GLCFoundations.CoherentNerve.Cocones
