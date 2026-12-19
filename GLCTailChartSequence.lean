import GLCTailChartCharts
import GLCTailChartTrack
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

open scoped LinearPost FieldStages.Weights
open LinearPost
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope (both_left both_right)
variable {J F : Type} [Field F] {D : shape (Site J) ⟶ ambient F} (A : Ch F) (z : ConeData D 0)
local notation "U" => LinearPost.nerve F

theorem identify {X Y Z P Q R S : Obj F} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : P ⟶ Q) (b : R ⟶ S) (h : edge (f ≫ g) = edge a) (e : edge g = edge b) :
    ∃ (t : P ⟶ R) (r : Q = S), edge t = edge f ∧ t ≫ b = a ≫ eqToHom r := by
  have i : X = P := congrArg (fun x => x.obj (edgePoint 0)) h
  have j : Y = R := congrArg (fun x => x.obj (edgePoint 0)) e
  have k : Z = Q := congrArg (fun x => x.obj (edgePoint 1)) h
  have l : Z = S := congrArg (fun x => x.obj (edgePoint 1)) e
  subst P R Q S
  obtain rfl := edge_injective e
  refine ⟨f,rfl,rfl,?_⟩
  rw [eqToHom_refl,comp_id]
  exact edge_injective h

variable (p : ∀ n, Choice A z n)

theorem connect (n : ℕ) :
    ∃ (t : (p n).C ⟶ (p (n+1)).C) (r : (p n).D = (p (n+1)).D),
      edge t = edge (transition (cell A z n)) ∧ t ≫ (p (n+1)).h = (p n).h ≫ eqToHom r := by
  let T := cell A z n
  apply identify (transition T) (PathRect.start (short12 T))
  · refine (triangle_faces _ _).2.2.symm.trans ((meet T).1.trans ?_)
    rw [(faces A z n).1,diagonal (p n)]
  refine (triangle_faces (transition T) _).2.1.symm.trans ((meet T).2.trans ?_)
  rw [(faces A z n).2,diagonal (p (n+1))]

theorem assemble :
    ∃ (L : ℕ ⥤ Obj F) (c : Cocone L), ∀ n,
      edge (L.map (homOfLE (Nat.le_succ n))) = edge (transition (cell A z n)) ∧
      edge (c.ι.app n) = edge (p n).h := by
  choose f r h w using connect A z p
  have e (n : ℕ) : (p n).D = (p 0).D := by
    induction n with
    | zero => rfl
    | succ n ih => exact (r n).symm.trans ih
  let L := Functor.ofSequence (X:=fun n => (p n).C) f
  let b : L ⟶ (Functor.const ℕ).obj (p 0).D :=
    NatTrans.ofSequence (fun n => (p n).h ≫ eqToHom (e n)) (by
      intro n
      change (Functor.ofSequence f).map _ ≫ (_ ≫ _) = _ ≫ 𝟙 _
      rw [Functor.ofSequence_map_homOfLE_succ,← assoc (f n) (p (n+1)).h (eqToHom (e (n+1))),w n,
        assoc (p n).h (eqToHom (r n)) (eqToHom (e (n+1))),eqToHom_trans,comp_id])
  refine ⟨L,⟨_,b⟩,fun n => ⟨?_,?_⟩⟩
  · exact (congrArg edge (Functor.ofSequence_map_homOfLE_succ f n)).trans (h n)
  have cast {V W W' : Obj F} (g : V ⟶ W) (e : W = W') :
      edge (g ≫ eqToHom e) = edge g := by subst W'; simp
  exact cast _ _

end GLCFoundations.TailChart
