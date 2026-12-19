import GLCRungsHull
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

open ChartColimit (fold fold_front fold_tip)
open CoherentNerve.Right (extend initial tip)

/-- Adjoin the final point to a possibly mixed operator. -/
def more (f : ⦋m⦌ ⟶ ⦋n+1⦌) := extend f ≫ fold n

theorem more_old (f : ⦋m⦌ ⟶ ⦋n+1⦌) (i : Fin (m+1)) :
    (more f).toOrderHom i.castSucc = f.toOrderHom i := by
  change (fold n).toOrderHom ((extend f).toOrderHom i.castSucc) = _
  rw [Right.extend_old]
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ (f.toOrderHom i).isLt))

theorem more_new (f : ⦋m⦌ ⟶ ⦋n+1⦌) :
    (more f).toOrderHom (Fin.last _) = Fin.last _ := by
  change (fold n).toOrderHom ((extend f).toOrderHom (Fin.last _)) = _
  rw [Right.extend_tip]
  exact Fin.ext (min_eq_right (Nat.le_succ (n+1)))

theorem more_pre (f : ⦋m⦌ ⟶ ⦋n+1⦌) (g : ⦋l⦌ ⟶ ⦋m⦌) :
    more (g ≫ f) = extend g ≫ more f := by rw [more,Right.extend_comp,assoc,more]

theorem more_front (g : ⦋m⦌ ⟶ ⦋n⦌) :
    more (g ≫ initial n) = extend g := by
  ext i : 3
  induction i using Fin.lastCases
  · exact (more_new _).trans (Right.extend_tip _).symm
  · exact (more_old _ _).trans (Right.extend_old _ _).symm

theorem only_old (f : ⦋m⦌ ⟶ ⦋n+1⦌)
    (h : f.toOrderHom (Fin.last _) ≠ Fin.last _) :
    ∃ g : ⦋m⦌ ⟶ ⦋n⦌, f = g ≫ initial n := by
  have a (i) : (f.toOrderHom i).val < n+1 :=
    Fin.lt_def.mp (lt_of_le_of_lt (f.toOrderHom.monotone (Fin.le_last i))
      (lt_of_le_of_ne (Fin.le_last _) h))
  exact ⟨SimplexCategory.Hom.mk ⟨fun i => ⟨_,a i⟩,fun _ _ e => f.toOrderHom.monotone e⟩,by
    ext i : 3;rfl⟩

/-- Repeat the last index, also in dimension zero. -/
def repeatLast (m : ℕ) : ⦋m+1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨min i.val m,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    fun _ _ h => min_le_min (Fin.le_def.mp h) le_rfl⟩

theorem more_repeat (f : ⦋m⦌ ⟶ ⦋n+1⦌)
    (h : f.toOrderHom (Fin.last _) = Fin.last _) :
    more f = repeatLast m ≫ f := by
  ext i : 3
  induction i using Fin.lastCases with
  | last =>
    have v : (repeatLast m).toOrderHom (Fin.last _) = Fin.last _ :=
      Fin.ext (min_eq_right (Nat.le_succ m))
    exact (more_new f).trans (h.symm.trans (congrArg f.toOrderHom v.symm))
  | cast i =>
    have v : (repeatLast m).toOrderHom i.castSucc = i :=
      Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    exact (more_old f i).trans (congrArg f.toOrderHom v.symm)

end GLCFoundations.Rungs
