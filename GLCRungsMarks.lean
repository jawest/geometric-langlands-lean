import GLCRungsFinal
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

namespace Example

/-- A countable quasicategory recording a natural number on every
2-simplex, including degenerate ones. Operators act by precomposition. -/
def marks : SSet.{1} where
  obj t := ULift.{1} ((⦋2⦌ ⟶ t.unop) → ℕ)
  map θ x := ULift.up (fun f => x.down (f ≫ θ.unop))
  map_id _ := by funext x; apply ULift.ext;funext f; simp
  map_comp _ _ := by funext x;apply ULift.ext;funext f;simp

theorem countable : Countable (Core marks) := by
  letI := operators
  letI (n : ℕ) : Countable (marks _⦋n⦌) :=
    inferInstanceAs (Countable (ULift.{1} ((⦋2⦌ ⟶ ⦋n⦌) → ℕ)))
  unfold Core
  infer_instance

/-- Extension against every subcomplex inclusion, by extending the
function on two-cells and assigning zero off its domain. -/
theorem extend {P : SSet.{1}} (A : P.Subcomplex) (f : (A : SSet) ⟶ marks) :
    ∃ g : P ⟶ marks, f = A.ι ≫ g := by
  let w (x : P _⦋2⦌) := if h : x ∈ A.obj _ then (f.app _ ⟨x,h⟩).down (𝟙 _) else 0
  let g : P ⟶ marks := {
    app t x := ULift.up (fun a => w (P.map a.op x))
    naturality := by
      intro t s θ
      funext x
      apply ULift.ext
      funext a
      change w (P.map a.op (P.map θ x)) = w (P.map (a ≫ θ.unop).op x)
      rw [op_comp,Quiver.Hom.op_unop,FunctorToTypes.map_comp_apply] }
  refine ⟨g,?_⟩
  apply NatTrans.ext
  funext t x
  apply ULift.ext
  funext a
  change (f.app _ x).down a = w (P.map a.op x.val)
  have b := congrArg (fun z => z.down (𝟙 ⦋2⦌)) (congrFun (f.naturality a.op) x)
  change _ = (f.app _ x).down (𝟙 _ ≫ a) at b
  rw [id_comp] at b
  unfold w
  rw [dif_pos (show P.map a.op x.val ∈ A.obj _ from A.map _ x.property)]
  exact b.symm

theorem quasi : SSet.Quasicategory marks where
  hornFilling' _ _ a _ _ := extend _ a

def markMore (x : marks _⦋n⦌) : marks _⦋n+1⦌ :=
  ULift.up fun f => if h : f.toOrderHom (Fin.last _) ≠ Fin.last _ then
    x.down (only_old f h).choose else 0

theorem old (x : marks _⦋n⦌) (f : ⦋2⦌ ⟶ ⦋n⦌) :
    (markMore x).down (f ≫ Right.initial n) = x.down f := by
  have h : (f ≫ Right.initial n).toOrderHom (Fin.last _) ≠ Fin.last _ :=
    (Fin.castSucc_lt_last _).ne
  have eq := (only_old _ h).choose_spec
  have v : (only_old _ h).choose = f := by
    ext i : 3
    exact Fin.ext (congrArg (fun θ => (θ.toOrderHom i).val) eq.symm)
  unfold markMore
  dsimp only
  rw [dif_pos h,v]

theorem new (x : marks _⦋n⦌) (f : ⦋2⦌ ⟶ ⦋n+1⦌)
    (h : f.toOrderHom (Fin.last _) = Fin.last _) : (markMore x).down f = 0 :=
  dif_neg (not_not.mpr h)

def cone {P : SSet.{1}} (p : P ⟶ marks) : EndCap p where
  top := ULift.up (fun _ => 0)
  add a := markMore (p.app _ a)
  head a := ULift.ext _ _ (funext (old _))
  tail a := ULift.ext _ _ (funext (fun f => new _ _ rfl))
  pull := by
    intro n m θ a
    rw [FunctorToTypes.naturality]
    apply ULift.ext
    funext f
    let x := p.app _ a
    change (markMore (marks.map θ.op x)).down f =
      (markMore x).down (f ≫ Right.extend θ)
    by_cases h : f.toOrderHom (Fin.last _) = Fin.last _
    · rw [new _ f h,new _ _ (show (Right.extend θ).toOrderHom (f.toOrderHom (Fin.last _)) =
        Fin.last _ by rw [h];exact Right.extend_tip θ)]
    obtain ⟨g,rfl⟩ := only_old f h
    rw [old,assoc,show Right.initial m ≫ Right.extend θ = θ ≫ Right.initial n from by
      ext i : 3;exact Right.extend_old _ _,←assoc,old]
    rfl

theorem filtered : FiniteCones marks := fun _ p => ⟨cone p⟩

end Example

end GLCFoundations.Rungs
