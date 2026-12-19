import GLCRungsColor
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

open PathExtension EndpointPath
open Cylinder (Mapped Shrinks)
open Stairs (post post_covers pull_target shrink_retract initial_shrink)

variable [SSet.Quasicategory S] (d : K ⟶ S)
/-- The vertex labelling cylinder compares both maps with fixed endpoints on
the full left mapping simplicial sets of pulled cocones. -/
theorem label_fiber (x y : ConeData d 0) :
    let g := forget K ≫ d
    let b := Cocones.restrict (d:=d) (forget K) rfl
    let f := Cocones.restrict (d:=g) (blank K) (e:=d) rfl
    let M := Mapped (b.app _ x) (b.app _ y)
    ∃ H : M ⊗ I ⟶ M, endpoint _ 0 ≫ H = 𝟙 _ ∧
      endpoint _ 1 ≫ H = post f (x:=b.app _ x) (y:=b.app _ y) rfl rfl ≫
        post b (x:=x) (y:=y) rfl rfl := by
  intro g b f M
  let L := colored K
  let m := hold L ≫ g
  let r (i : Fin 2) := Cocones.restrict (d:=m) (endpoint L i) (e:=g) rfl
  let l := Cocones.restrict (d:=g) (hold L) rfl
  let j := Cocones.restrict (d:=g) (fade K) (e:=m) rfl
  let u := b.app _ x
  let v := b.app _ y
  have c : Covers (r 1) := FiniteSubcomplex.Envelope.covers (Capped.endClosure L) rfl
  have k := post_covers c (l.app _ u) (l.app _ v)
  let a : Fin 2 → (M ⟶ Mapped (l.app _ u) (l.app _ v)) :=
    Fin.cases (post l rfl rfl) (fun _ => post j rfl rfl)
  obtain ⟨H,_,q⟩ := k.cylinder (hold M) a (by intro i;fin_cases i <;> rfl)
  refine ⟨H ≫ post (r 0) rfl rfl,?_,?_⟩
  · rw [←assoc,q];rfl
  rw [←assoc,q];rfl

theorem label_initial (x : ConeData d 0) (hx : IsColimitVertex d x) :
    IsColimitVertex (forget K ≫ d) ((Cocones.restrict (forget K) rfl).app _ x) := by
  let g := forget K ≫ d
  let b := Cocones.restrict (d:=d) (forget K) rfl
  let f := Cocones.restrict (d:=g) (blank K) (e:=d) rfl
  letI := under_quasi g
  apply FieldStages.Weights.Transport.initial_of_left
  intro y
  obtain ⟨z,l,t,u⟩ := Capped.compare (d:=g) (fade K) (forget K ≫ blank K)
    rfl (start K) (finish K) rfl y
  rw [← l]
  apply pull_target (target g) (target_lifts g) z
    (show Cylinder.Witness S z.tip by rw [u];exact Capped.identity _)
  rw [t]
  obtain ⟨H,a,c⟩ := label_fiber d x (f.app _ y)
  exact shrink_retract (post f rfl rfl) (post b rfl rfl) H a c (initial_shrink hx (f.app _ y))


theorem label_reflect (x : ConeData (forget K ≫ d) 0)
    (h : IsColimitVertex (forget K ≫ d) x) :
    IsColimitVertex d ((Cocones.restrict (d:=forget K ≫ d) (blank K) (e:=d) rfl).app _ x) :=
  Capped.descend (forget K) (blank K) rfl (fade K) rfl (start K) (finish K) h

end GLCFoundations.Rungs
