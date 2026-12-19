import GLCOverlapReturn
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right ( tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cylinder (revTime revTime_map)
variable {W M : SSet.{u+1}} {z : W _⦋0⦌}

def fromOpposite (F : reverse M ⊗ 𝕀 ⟶ Fixed.SliceAt (W := W) z) :
    M ⊗ 𝕀 ⟶ Tail (X := W) z where
  app t x := ⟨(F.app t (x.1,revTime x.2)).val,by
    rw [← Fixed.last_index]
    exact (F.app t (x.1,revTime x.2)).property⟩
  naturality := by
    intro t s φ
    funext x
    apply Subtype.ext
    change (F.app s (M.map φ x.1,revTime (EndpointPath.I.map φ x.2))).val =
      W.map (extend (arr φ.unop)).op (F.app t (x.1,revTime x.2)).val
    have e : (reverse M).map (Cylinder.revMap φ) x.1 = M.map φ x.1 :=
      congrArg (fun f => M.map f x.1) (Fixed.rev_rev φ)
    rw [revTime_map,← e]
    refine (congrArg (fun a : (Fixed.SliceAt (W := W) z).obj s => a.val)
      (congrFun (F.naturality (Cylinder.revMap φ)) (x.1,revTime x.2))).trans ?_
    change W.map (Span.turn (Span.shift (Span.turn (arr φ.unop)))).op _ = _
    rw [Fixed.moveIndex,Span.turn_turn]

open SpaceBridge (Out)
variable {U V B : SSet.{u+1}} {d : U ⟶ B} {b y : ConeData d 0} {r : V ⟶ U}
  {q : ConeData (r ≫ d) 0} {e : ConeData (r ≫ d) 1}

local notation "R" => restrict (d := d) r rfl
local notation "WW" => under (r ≫ d)

/-- Supply the moved-source part of the descent data directly from Probe.
Only the overlap cylinder remains to be matched. -/
theorem moved (test : Probe.Tested b q e)
    (A : M.Subcomplex) (m : (A : SSet) ⟶ Out b y) :
    ∃ (N : M ⟶ Out q ((R).app _ y))
      (F : (A : SSet) ⊗ 𝕀 ⟶ Tail (X := WW) ((R).app _ y)),
      (∀ t x i, (start _).app t (F.app t (x,i)) = route (X := WW) e i) ∧
      (∀ t (x : A.obj t), (F.app t (x,clock t 0)).val = (N.app t x.val).val) ∧
      ∀ t x, (F.app t (x,clock t 1)).val = (R).app _ (m.app t x).val := by
  obtain ⟨⟨n,f⟩,ext⟩ := test y A m
  obtain ⟨N,h⟩ := ext n f
  obtain ⟨F,v,l,u⟩ := f
  refine ⟨N,fromOpposite F,?_,?_,fun t x => l t x⟩
  · intro t x i
    refine (Fixed.project (W := WW) _).symm.trans ((v t x (revTime i)).trans ?_)
    change (WW).map (Span.turn (Span.turn (arr i.down))).op _ = _
    rw [Span.turn_turn]
    rfl
  exact fun t x => (u t x).trans (congrArg Subtype.val (congrFun (NatTrans.congr_app h.symm t) x))

end GLCFoundations.FilteredField.Overlap
