import GLCDiscardBoundary
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
variable {k : Type u} [Field k]
open Direct
open scoped ZeroObject
open CategoryTheory.Category
open Cocones.Assembly PathExtension EndpointPath
open CoherentNerve.Span (clock)
variable {X Y Z : SSet.{u+1}} {n : ℕ} {t : SimplexCategoryᵒᵖ}

open CoherentNerve.Span.Under (RightInitial)
variable {p : X ⟶ Z} {R : X ⟶ X} (H : X ⊗ I ⟶ X)

/-- A vertical deformation allows us to correct a whole boundary
simultaneously, without moving the chosen apex simplex. -/
theorem repair (hp : Cylinder.Left p)
    (a : ∀ t x, H.app t (x,clock t 0) = R.app t x)
    (b : ∀ t x, H.app t (x,clock t 1) = x)
    (v : ∀ t x i, p.app t (H.app t (x,i)) = p.app t x)
    (w : Shell X n) {z : X _⦋n+1⦌} (e : (w.map R).Matches z) :
    ∃ y, w.Matches y := by
  let f := SSet.yonedaEquiv.symm z
  let u := hold (Δ[n+1] : SSet.{u+1}) ≫ f ≫ p
  let g := (wall w ▷ I) ≫ H
  have k (t) (x : (∂Δ[n+1] : SSet.{u+1}).obj t) :
      R.app t ((wall w).app t x) = f.app t x.val := by
    refine Eq.trans ?_ ((wall_matches _).mp e t x).symm
    exact (congrFun (R.naturality (factors x).choose_spec.choose.op) (w.face (factors x).choose))
  obtain ⟨L,_,_,r⟩ := Cylinder.lift hp (∂Δ[n+1]) u f g (fun _ _ => rfl)
    (fun t x i => (v t ((wall w).app t x) i).trans
      ((v t ((wall w).app t x) (clock t 0)).symm.trans
        (congrArg (p.app t) ((a t _).trans (k t x)))))
    (fun t x => (a _ _).trans (k t x))
  refine ⟨SSet.yonedaEquiv (endpoint _ 1 ≫ L),(wall_matches w).mpr ?_⟩
  rw [Equiv.symm_apply_apply]
  exact fun t x => (r t x _).trans (b t _)

theorem deform_initial [SSet.Quasicategory X] (hp : Cylinder.Left p)
    (i : Y ⟶ X) (r : X ⟶ Y) (e : i ≫ r = 𝟙 _)
    (a : ∀ t x, H.app t (x,clock t 0) = (r ≫ i).app t x)
    (b : ∀ t x, H.app t (x,clock t 1) = x)
    (v : ∀ t x l, p.app t (H.app t (x,l)) = p.app t x)
    {y : Y _⦋0⦌} (hy : RightInitial y) : RightInitial (i.app _ y) := by
  have u := anchored_of_initial hy
  have h : Anchored (i.app _ y) := by
    constructor
    · intro z
      let w : Shell X 0 := ⟨![z,i.app _ y],trivial⟩
      obtain ⟨q,hq,tq⟩ := u.edge (r.app _ z)
      have m : (w.map r).Matches q := by
        intro j
        fin_cases j
        · exact tq
        exact hq.trans (congrFun (NatTrans.congr_app e _) y).symm
      obtain ⟨d,hd⟩ := repair H hp a b v w (Shell.project _ i m)
      exact ⟨d,hd 1,hd 0⟩
    intro n w l z q
    let W := w.cone z l q
    let T := W.map r
    have d : T.start = y :=
      (source_map r _).trans ((congrArg (r.app _) (l 0)).trans (congrFun (NatTrans.congr_app e _) y))
    have c : Covers (Cylinder.out T.start) := d.symm ▸ Layer.out_covers u
    obtain ⟨s,hs,ts⟩ := c.lift T.rest (T.face 0) T.opposite_face
    obtain ⟨d,hd⟩ := repair H hp a b v W (Shell.project _ i (T.recover hs ts))
    exact ⟨d,(Shell.cone_matches w z l q d).mp hd⟩
  exact ⟨inferInstance,fun z =>
    (Transport.right_out (Layer.out_covers h) z).up Transport.unit_contracts⟩

end GLCFoundations.FieldStages.Weights.Discard
