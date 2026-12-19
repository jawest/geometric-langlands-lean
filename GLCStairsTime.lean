import GLCStairsFiber
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.Stairs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m : ℕ}

open MonoidalCategory PathExtension EndpointPath
open Cylinder (Mapped Shrinks)
open CoherentNerve.Span (reverse)
open Reflection (reverse_face)
open Capped (forgetTime atZero)

theorem pull_target {X : SSet.{u+1}} [SSet.Quasicategory X]
    (p : X ⟶ S) (hp : Lifting.BeforeLast p) (e : X _⦋1⦌)
    (h : Cylinder.Witness S (p.app _ e)) (x : X _⦋0⦌)
    (hy : Shrinks (Mapped x (X.δ 0 e))) : Shrinks (Mapped x (X.δ 1 e)) := by
  have w : Cylinder.Lifted (reverse X) e :=
    (Cylinder.RightTwo.lifted (E := reverse X) (X := reverse S)
      (p := Cylinder.flipProjection p) (e := e) (Cylinder.flipProjection_two p hp)
      (Cylinder.witness_reverse _ h)).some
  have s : X.δ 2 w.b = e := (reverse_face (S:=X) 0 w.b).symm.trans w.second
  have d : X.δ 1 w.b = X.σ 0 (X.δ 1 e) := by
    have t := w.diagB
    rw [reverse_face,reverse_face] at t
    refine t.trans ?_
    change X.map (CoherentNerve.Span.turn (SimplexCategory.σ 0)).op (X.δ 1 e) = _
    rw [show CoherentNerve.Span.turn (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 from
      by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _]
    rfl
  refine Cylinder.retract (Cylinder.out_left x) w.b d (by rw [s]) ?_ ?_ hy
  · exact (congrFun (X.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) w.b).symm.trans
      (congrArg (X.δ 0) s)
  rw [← show X.δ 0 (X.δ 1 w.b) = X.δ 0 (X.δ 0 w.b) from
    congrFun (X.δ_comp_δ (i := (0 : Fin 2)) le_rfl) _,d]
  exact congrFun (X.δ_comp_σ_self (i := (0 : Fin 1))) _

variable {J : Type u} [SmallCategory J] [SSet.Quasicategory S] (d : shape J ⟶ S)

/-- The indexing cylinder compares both maps with fixed endpoints on
the full left mapping simplicial sets of pulled cocones. -/
theorem time_fiber (x y : ConeData d 0) :
    let g := forgetTime J ≫ d
    let b := Cocones.restrict (d:=d) (forgetTime J) rfl
    let f := Cocones.restrict (d:=g) (atZero J) (e:=d) rfl
    let M := Mapped (b.app _ x) (b.app _ y)
    ∃ H : M ⊗ I ⟶ M, endpoint _ 0 ≫ H = 𝟙 _ ∧
      endpoint _ 1 ≫ H = post f (x:=b.app _ x) (y:=b.app _ y) rfl rfl ≫
        post b (x:=x) (y:=y) rfl rfl := by
  intro g b f M
  let K := shape (J × ℕ)
  let m := hold K ≫ g
  let r (i : Fin 2) := Cocones.restrict (d:=m) (endpoint K i) (e:=g) rfl
  let l := Cocones.restrict (d:=g) (hold K) rfl
  let j := Cocones.restrict (d:=g) (Capped.slide J) (e:=m) rfl
  let u := b.app _ x
  let v := b.app _ y
  have c : Covers (r 1) := FiniteSubcomplex.Envelope.covers (Capped.endClosure K) rfl
  have k := post_covers c (l.app _ u) (l.app _ v)
  let a : Fin 2 → (M ⟶ Mapped (l.app _ u) (l.app _ v)) :=
    Fin.cases (post l rfl rfl) (fun _ => post j rfl rfl)
  obtain ⟨H,_,q⟩ := k.cylinder (hold M) a (by intro i;fin_cases i <;> rfl)
  refine ⟨H ≫ post (r 0) rfl rfl,?_,?_⟩
  · rw [←assoc,q];rfl
  rw [←assoc,q];rfl

theorem time_initial (x : ConeData d 0) (hx : IsColimitVertex d x) :
    IsColimitVertex (forgetTime J ≫ d) ((Cocones.restrict (forgetTime J) rfl).app _ x) := by
  let g := forgetTime J ≫ d
  let b := Cocones.restrict (d:=d) (forgetTime J) rfl
  let f := Cocones.restrict (d:=g) (atZero J) (e:=d) rfl
  letI := under_quasi g
  apply FieldStages.Weights.Transport.initial_of_left
  intro y
  obtain ⟨z,l,t,u⟩ := Capped.compare (d:=g) (Capped.slide J) (forgetTime J ≫ atZero J)
    rfl (Capped.start J) (Capped.finish J) rfl y
  rw [← l]
  apply pull_target (target g) (target_lifts g) z
    (show Cylinder.Witness S z.tip by rw [u];exact Capped.identity _)
  rw [t]
  obtain ⟨H,a,c⟩ := time_fiber d x (f.app _ y)
  exact shrink_retract (post f rfl rfl) (post b rfl rfl) H a c (initial_shrink hx (f.app _ y))

/-- Coherent finality for Ladder at every diagram into a quasicategory.
There is no prior existence hypothesis on either colimit. -/
theorem initial_iff [IsFiltered J] [CountableCategory J] (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (Ladder.Slice.inclusion J ≫ d)
      ((Cocones.restrict (Ladder.Slice.inclusion J) rfl).app _ x) :=
  ⟨fun h => (axis_iff (forgetTime J ≫ d)
    ((Cocones.restrict (forgetTime J) rfl).app _ x)).mp (time_initial d x h),reflect d x⟩

end GLCFoundations.Stairs
