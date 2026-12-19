import GLCRayConeRelative
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.RayCone
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FieldStages.Weights.Telescope (naturals inclusion generator)
open PathExtension EndpointPath
open Rungs (Resolution colored blank)
variable {K S U : SSet.{u+1}} {n : ℕ}

variable (R : Resolution K) (d : K ⟶ S)

abbrev cut : under d ⟶ under (R.ray ≫ d) := Cocones.restrict R.ray rfl

/-- Two simplicial homotopies relative to the tip projection. -/
structure Extension where
  extend : under (R.ray ≫ d) ⟶ under d
  tip : extend ≫ target d = target (R.ray ≫ d)
  retract : Relative (target (R.ray ≫ d)) (𝟙 _) (extend ≫ cut R d)
  recover : Relative (target d) (𝟙 _) (cut R d ≫ extend)
  universal : ∀ v : ConeData (R.ray ≫ d) 0, IsColimitVertex _ v →
    IsColimitVertex d (extend.app _ v)

variable [SSet.Quasicategory S]

/-- Lift through the entire spine comparison. The first cylinder
incorporates the change of labels before lifting back to the ordinal. -/
theorem extensions : Nonempty (Extension R d) := by
  let g := Rungs.forget K ≫ d
  let b := Cocones.restrict (d:=d) (Rungs.forget K) rfl
  let f := Cocones.restrict (d:=g) (blank K) (e:=d) rfl
  let r := Cocones.restrict (d:=g) R.path rfl
  let F := Stairs.series R.c R.norm g
  let s := Stairs.sectionMap R.c R.norm g
  have su : s ≫ F.toUnion = 𝟙 _ := by
    apply NatTrans.ext
    funext t x
    exact Stairs.back R.c R.norm g (n:=t.unop.len) x
  have e := Stairs.spine_eq R.c R.norm g R.path R.step
  let q := Cocones.restrict inclusion e
  have sq : s ≫ F.toSpine = r ≫ q := by
    apply NatTrans.ext
    funext t x
    exact Stairs.on_parameters R.c R.norm g R.path R.step (n:=t.unop.len) x
  obtain ⟨l,h⟩ := F.spine_covers.section_exists
  let j := q ≫ l
  have a : j ≫ F.toSpine = q := by unfold j;rw [assoc,h,comp_id]
  let u := j ≫ F.toUnion ≫ f
  refine ⟨⟨u,?_,?_,?_,?_⟩⟩
  · exact congrArg (fun p => p ≫ target F.seq) a
  · have h₁ : Relative (target g) (j ≫ F.toUnion)
        ((u ≫ b ≫ s) ≫ F.toUnion) := by
      rw [assoc u,assoc b,su,comp_id]
      exact (label_homotopy d).pre (j ≫ F.toUnion)
    have h₂ := relative_lift F.union_covers h₁
    have h₃ := h₂.post F.toSpine (target F.seq) (𝟙 S) (by rw [comp_id];rfl)
    rw [a,assoc u,assoc b,sq] at h₃
    exact relative_lift (FieldStages.Weights.Telescope.Ordinal.covers e)
      (q:=target F.seq) (a:=𝟙 _) (b:=u ≫ cut R d) h₃
  · have v : (b ≫ s) ≫ F.toSpine = (cut R d ≫ j) ≫ F.toSpine := by
      rw [assoc,assoc,sq,a]
      rfl
    have k := (relative_equal F.spine_covers v).post (F.toUnion ≫ f) (target d)
      (target F.seq) rfl
    rw [assoc,←assoc s,su,id_comp,assoc] at k
    exact k
  · intro v hv
    have hq := (FieldStages.Weights.Telescope.Ordinal.initial_iff e v).mp hv
    have k := F.initial_iff_spine (j.app _ v)
    have w : F.toSpine.app (op ⦋0⦌) (j.app (op ⦋0⦌) v) = q.app (op ⦋0⦌) v :=
      congrFun (NatTrans.congr_app a _) v
    rw [w] at k
    exact Rungs.label_reflect d _ (k.mp hq)

end GLCFoundations.RayCone
