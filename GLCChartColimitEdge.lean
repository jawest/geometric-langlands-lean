import GLCBranchRectTest
import GLCCappedTest
import GLCEnvelopePerfect
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

theorem compose {f : X ⟶ Y} {g : Y ⟶ S} (h : BeforeLast f) (v : BeforeLast g) :
    BeforeLast (f ≫ g) := by
  intro n i hi w a e
  obtain ⟨b,p,r⟩ := v hi (w.map f) a e
  obtain ⟨c,q,t⟩ := h hi w b p
  exact ⟨c,q,(congrArg (g.app _) t).trans r⟩

theorem between (e : X _⦋1⦌) (l : RightInitial (X.δ 1 e)) (r : RightInitial (X.δ 0 e)) :
    Witness X e := by
  obtain ⟨f,h,g⟩ := (anchored_of_initial r).edge (X.δ 1 e)
  obtain ⟨a,u,v,w⟩ := Capped.round (anchored_of_initial l) e f rfl h.symm g
  obtain ⟨b,i,j,m⟩ := Capped.round (anchored_of_initial r) f e h g rfl
  exact ⟨a,b,u,m,w.trans i.symm,v,j⟩

theorem test_edge (p : X ⟶ S) (hp : BeforeLast p) (e : X _⦋1⦌)
    (h : RightInitial (X.δ 1 e)) :
    RightInitial (X.δ 0 e) ↔ Witness S (p.app _ e) :=
  ⟨fun r => FiniteSubcomplex.Envelope.witness_map p (between e h r),
    fun r => Cylinder.push_initial p hp e r h⟩

def pt (x : X _⦋0⦌) : Δ[0] ⟶ X := SSet.yonedaEquiv.symm x

def pointCone (e : X _⦋1⦌) : ConeData (pt (X.δ 1 e)) 0 :=
  pack _ e (by
    unfold pt
    rw [Equiv.apply_symm_apply,show front 0 0 = SimplexCategory.δ (1 : Fin 2) from by
      ext i : 3;fin_cases i;rfl];rfl)

theorem point_read (e : X _⦋1⦌) : read (pointCone e) = e := read_pack _ _ _

theorem last_read (x : X _⦋0⦌) : read (lastCone (pt x)) = X.σ 0 x := by
  rw [lastCone_read,pt,Equiv.apply_symm_apply,show crush 0 0 = SimplexCategory.σ (0 : Fin 1)
    from by ext i : 3; exact @Subsingleton.elim (Fin 1) _ _ _]
  rfl

theorem point_faces {d : Δ[0] ⟶ X} (a : ConeData d 1) :
    read ((under d).δ 1 a) = X.δ 2 (read a) ∧
    read ((under d).δ 0 a) = X.δ 1 (read a) ∧ a.tip = X.δ 0 (read a) := by
  refine ⟨(read_pull a _).trans ?_,(read_pull a _).trans ?_,(read_tip a).symm.trans ?_⟩
  · erw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (2 : Fin 3)
      from by ext i : 3;fin_cases i <;> rfl];rfl
  · erw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ (1 : Fin 3)
      from by ext i : 3;fin_cases i <;> rfl];rfl
  rw [show Cocones.back 0 1 = SimplexCategory.δ (0 : Fin 3)
    from by ext i : 3;fin_cases i <;> rfl];rfl

end GLCFoundations.ChartColimit
