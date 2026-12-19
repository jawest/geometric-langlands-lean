import GLCOverlapWindow
import GLCEnvelopeCovers
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

/-- Retain the initial run at time zero, then repeat the added vertex. -/
def select (b : ⦋n⦌ ⟶ ⦋1⦌) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if b.toOrderHom i = 0 then i.castSucc else Fin.last _,by
    intro i j h
    by_cases e : b.toOrderHom j = 0
    · have f := le_antisymm ((b.toOrderHom.monotone h).trans e.le) (Fin.zero_le _)
      simpa only [if_pos e,if_pos f] using (Fin.castSucc_le_castSucc_iff.mpr h)
    simp only [if_neg e]
    exact Fin.le_last _⟩

theorem select_pull (b : ⦋n⦌ ⟶ ⦋1⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    select (f ≫ b) ≫ extend f = f ≫ select b := by
  ext i : 3
  change (extend f).toOrderHom
    (if b.toOrderHom (f.toOrderHom i) = 0 then i.castSucc else Fin.last _) =
    if b.toOrderHom (f.toOrderHom i) = 0 then (f.toOrderHom i).castSucc else Fin.last _
  split
  · exact Right.extend_old f i
  exact Right.extend_tip f

variable (c : EndCap (𝟙 K))

def sweep : reverse K ⊗ 𝕀 ⟶ reverse K where
  app t z := K.map (select (arr (Cylinder.revTime.{u+1,u+1} z.2).down)).op (c.add (n := t.unop.len) z.1)
  naturality := by
    intro t s φ
    funext z
    let f := Span.turn (arr φ.unop)
    change K.map (select (arr (Cylinder.revTime.{u+1,u+1} (EndpointPath.I.map φ z.2)).down)).op
      (c.add (K.map f.op z.1)) = K.map f.op (K.map _ (c.add (n := t.unop.len) z.1))
    rw [Cylinder.revTime_map,c.pull,← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
      ← op_comp,← op_comp]
    exact congrArg (fun θ : ⦋s.unop.len⦌ ⟶ ⦋t.unop.len+1⦌ => K.map θ.op (c.add z.1))
      (select_pull (arr (Cylinder.revTime.{u+1,u+1} z.2).down) f)

theorem first (t) (z : K.obj t) :
    (sweep c).app t (z,clock t 0) = Cylinder.point c.top t := by
  change K.map (select (SimplexCategory.const _ _ 1)).op (c.add (n := t.unop.len) z) = _
  rw [show select (SimplexCategory.const ⦋t.unop.len⦌ ⦋1⦌ 1) = down _ ≫ Right.tip _ from by
    ext i : 3; rfl,op_comp,FunctorToTypes.map_comp_apply,c.tail]
  rfl

theorem last (t) (z : K.obj t) : (sweep c).app t (z,clock t 1) = z := by
  change K.map (select (SimplexCategory.const _ _ 0)).op (c.add (n := t.unop.len) z) = _
  rw [show select (SimplexCategory.const ⦋t.unop.len⦌ ⦋1⦌ 0) = Right.initial _ from by
    ext i : 3; rfl,c.head]
  rfl

end GLCFoundations.FilteredField.Matching
