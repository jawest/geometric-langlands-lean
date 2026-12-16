import GLCAssembleBridge

/-! # Gluing the two comparisons to any specified apex cocone

Lift the old leg and its triangle first. The other triangle is a zeroth
horn over the prescribed triangle with that diagonal already fixed.
Only then lift its new leg through the boundary restriction.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open Shell (source)
open Span.Under (Joined)
namespace Frame
variable (F : Frame P X Y B S)

theorem one_horn {p : B ⟶ S} (hp : BeforeLast p) (a b : B _⦋1⦌)
    (e : B.δ 0 a = B.δ 1 b) (z : S _⦋2⦌)
    (l : S.δ 2 z = p.app _ a) (r : S.δ 0 z = p.app _ b) :
    ∃ q : B _⦋2⦌, B.δ 2 q = a ∧ B.δ 0 q = b ∧ p.app _ q = z := by
  let w : Fan B (1 : Fin 3) := {
    face := fun j _ => if j = 0 then b else a
    overlap := by
      intro i j _ hi hj
      fin_cases i <;> fin_cases j <;> first
        | exact (hi rfl).elim
        | exact (hj rfl).elim
        | exact e }
  have t : (w.map p).Matches z := by
    intro i h; fin_cases i
    · exact r
    · exact (h rfl).elim
    exact l
  obtain ⟨q,h,u⟩ := relative_fan hp (by decide : (1 : Fin 3) < Fin.last 2) w z t
  exact ⟨q,h 2 (by decide),h 0 (by decide),u⟩

theorem zero_horn {p : B ⟶ S} (hp : BeforeLast p) (a b : B _⦋1⦌)
    (e : B.δ 1 a = B.δ 1 b) (z : S _⦋2⦌)
    (l : S.δ 2 z = p.app _ a) (r : S.δ 1 z = p.app _ b) :
    ∃ q : B _⦋2⦌, B.δ 2 q = a ∧ B.δ 1 q = b ∧ p.app _ q = z := by
  let w : Fan B (0 : Fin 3) := {
    face := fun j _ => if j = 1 then b else a
    overlap := by
      intro i j ij hi _
      fin_cases i <;> fin_cases j <;> first
        | exact (hi rfl).elim
        | exact (not_le_of_gt (by decide) ij).elim
        | exact e }
  have t : (w.map p).Matches z := by
    intro i h; fin_cases i
    · exact (h rfl).elim
    · exact r
    exact l
  obtain ⟨q,h,u⟩ := relative_fan hp (by decide : (0 : Fin 3) < Fin.last 2) w z t
  exact ⟨q,h 2 (by decide),h 1 (by decide),u⟩

structure Lifts (F : Frame P X Y B S) : Prop where
  old : BeforeLast (F.a ≫ F.t)
  overlap : BeforeLast F.t
  rim : BeforeLast F.b

theorem span_point (h : F.Lifts) (q : F.apexes _⦋0⦌) :
    ∃ z, F.toSpan.app _ z = q := by
  have l := q.front
  have r := q.other
  have s := q.shared
  erw [Span.base_zero] at l r
  erw [Span.seam_zero] at s
  have lo : S.δ 1 (S.δ 0 q.left) = (F.a ≫ F.t).app _ F.x := by
    refine (SSet.δ_comp_δ_apply (Fin.zero_le (1 : Fin 2)) q.left).symm.trans ?_
    refine (congrArg (S.δ 0) l).trans ?_
    exact (FunctorToTypes.naturality _ _ F.t (SimplexCategory.δ 0).op F.α).symm.trans
      (congrArg (F.t.app _) F.left)
  obtain ⟨x,hx,ex⟩ := lift_edge h.old F.x _ lo
  have e : B.δ 0 F.α = B.δ 1 (F.a.app _ x) :=
    F.left.trans ((congrArg (F.a.app _) hx.symm).trans
      (FunctorToTypes.naturality _ _ F.a (SimplexCategory.δ 1).op x))
  obtain ⟨u,hu,tu,pu⟩ := one_horn h.overlap _ _ e _ l ex.symm
  have same : B.δ 1 F.β = B.δ 1 (B.δ 1 u) :=
    F.same.symm.trans ((congrArg (B.δ 1) hu.symm).trans
      (SSet.δ_comp_δ_apply (le_refl (1 : Fin 2)) u))
  obtain ⟨v,hv,tv,pv⟩ := zero_horn h.overlap _ _ same q.right r
    (s.symm.trans ((congrArg (S.δ 1) pu.symm).trans
      (FunctorToTypes.naturality _ _ F.t (SimplexCategory.δ 1).op u).symm))
  have hi : B.δ 1 (B.δ 0 v) = F.b.app _ F.y :=
    (SSet.δ_comp_δ_apply (Fin.zero_le (1 : Fin 2)) v).symm.trans
      ((congrArg (B.δ 0) hv).trans F.right)
  obtain ⟨y,hy,ey⟩ := lift_edge h.rim F.y _ hi
  let j : Joined F.α F.β 0 := ⟨u,v,by erw [Span.base_zero]; exact hu,
    by erw [Span.base_zero]; exact hv,by erw [Span.seam_zero]; exact tv.symm⟩
  exact ⟨⟨x,y,j,(source_zero _).trans hx,(source_zero _).trans hy,tu,ey.symm⟩,Joined.ext pu pv⟩

end Frame
end GLCFoundations.CoherentNerve.Cocones.Assembly
