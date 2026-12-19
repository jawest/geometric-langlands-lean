import GLCStairsTransfer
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
open Cylinder (Mapped Shrinks point slice out)
open Span.Under (D drop D_face)
open CoherentNerve.Span (clock reverse)
variable {X Y : SSet.{u+1}}

def post (p : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (a : p.app _ x = x') (b : p.app _ y = y') : Mapped x y ⟶ Mapped x' y' where
  app t z := ⟨⟨p.app _ z.val.val,
    (source_map p (n:=t.unop.len) z.val.val).trans ((congrArg (p.app _) z.val.property).trans a)⟩,by
      change Y.δ 0 (p.app _ z.val.val) = Cylinder.point y' t
      refine (congrFun (p.naturality (SimplexCategory.δ (0 : Fin (t.unop.len+2))).op) z.val.val).symm.trans ?_
      exact (congrArg (p.app _) z.property).trans ((point_map _ _ _).trans
        (congrArg (fun w => Cylinder.point w t) b))⟩
  naturality _ _ θ := funext fun z => Subtype.ext (Subtype.ext
    (congrFun (p.naturality (Span.shift (Right.arr θ.unop)).op) z.val.val))

theorem post_covers {p : X ⟶ Y} (h : Covers p) (x y : X _⦋0⦌) :
    Covers (post p (x:=x) (y:=y) rfl rfl) := by
  constructor
  · intro z
    obtain ⟨v,l,r,e⟩ := covers_edge h x y z.val.val
      ((source_zero _).symm.trans z.val.property) (z.property.trans (point_zero _))
    exact ⟨⟨⟨v,(source_zero _).trans l⟩,r.trans (point_zero _).symm⟩,Subtype.ext (Subtype.ext e)⟩
  intro n w z hz
  let v := w.map ((Cylinder.fiber (out x) y).ι ≫ (slice x).ι)
  have m : v.Based x := fun j => (w.face j).val.property
  have e : (v.map (drop X)).Matches (Cylinder.point y (op ⦋n+1⦌)) := fun j =>
    (congrFun ((constant Δ[0] y).naturality (SimplexCategory.δ j).op)
      (ULift.up (SimplexCategory.const _ _ 0))).symm.trans (w.face j).property.symm
  have k : ((v.cone _ m e).map p).Matches z.val.val := by
    intro j
    induction j using Fin.cases with
    | zero => exact z.property.trans (point_map _ _ _).symm
    | succ j =>
      have t := congrArg (fun a => a.val.val) (hz j)
      change (D Y).δ j z.val.val = _ at t
      rw [D_face] at t
      exact t
  obtain ⟨a,r,s⟩ := h.lift _ _ k
  obtain ⟨i,j⟩ := (v.cone_matches _ m e _).mp r
  have g := (source_tail (X := X) a).trans ((congrArg (Shell.source X n) (i 0)).trans (m 0))
  exact ⟨⟨⟨a,g⟩,j⟩,fun l => Subtype.ext (Subtype.ext (i l)),Subtype.ext (Subtype.ext s)⟩

theorem initial_shrink {x : X _⦋0⦌} (h : Span.Under.RightInitial x) (y : X _⦋0⦌) :
    Shrinks (Mapped x y) := by
  have hp := Layer.out_covers (anchored_of_initial h)
  obtain ⟨s,e⟩ := hp.section_exists
  let c := constant (𝟙_ SSet) y ≫ s
  have hc : c ≫ out x = constant _ y := by unfold c;rw [assoc,e,comp_id]
  let f := (Cylinder.fiber (out x) y).ι
  let a : Fin 2 → (Mapped x y ⟶ (slice x : SSet)) :=
    Fin.cases f (fun _ => ChosenFiniteProducts.toUnit _ ≫ c)
  have hq (i) : a i ≫ out x = endpoint _ i ≫ constant _ y := by
    fin_cases i
    · exact NatTrans.ext (funext fun _ => funext fun z => z.property)
    change (ChosenFiniteProducts.toUnit _ ≫ c) ≫ out x = _
    rw [assoc,hc]
    rfl
  obtain ⟨H,v,k⟩ := hp.cylinder _ a hq
  exact ⟨Cylinder.inside c (fun t a => congrFun (NatTrans.congr_app hc t) a),
    Cylinder.inside H (fun t a => congrFun (NatTrans.congr_app v t) a),
    fun t z => Subtype.ext (congrFun (NatTrans.congr_app (k 0) t) z),
    fun t z => Subtype.ext (congrFun (NatTrans.congr_app (k 1) t) z)⟩

theorem shrink_retract {x y : X _⦋0⦌} [SSet.Quasicategory X]
    (f : Mapped x y ⟶ Y) (g : Y ⟶ Mapped x y)
    (H : Mapped x y ⊗ I ⟶ Mapped x y)
    (a : endpoint _ 0 ≫ H = 𝟙 _) (b : endpoint _ 1 ≫ H = f ≫ g)
    (h : Shrinks Y) : Shrinks (Mapped x y) := by
  obtain ⟨c,W,l,r⟩ := h
  let M := Mapped x y
  let j := (Cylinder.fiber (out x) y).ι
  let d : Fin 2 → (M ⊗ I ⟶ M) := Fin.cases (hold _) (fun _ => (f ▷ I) ≫ W ≫ g)
  have e (k : Fin 2) (t) (z : M.obj t) :
      (d k).app t (z,clock t 0) = H.app t (z,clock t k) := by
    fin_cases k
    · exact (congrFun (NatTrans.congr_app a t) z).symm
    exact (congrArg (g.app t) (l t (f.app t z))).trans (congrFun (NatTrans.congr_app b t) z).symm
  obtain ⟨F,hF,hj⟩ := Cylinder.square (M:=M) (Cylinder.out_left x)
    (constant _ y) (H ≫ j) (fun k => d k ≫ j)
    (fun t z i => (H.app t (z,i)).property)
    (fun k t z i => ((d k).app t (z,i)).property)
    (fun k t z => congrArg (j.app t) (e k t z))
  exact ⟨c ≫ g,Cylinder.inside F (fun t z => hF t z.1 z.2),
    fun t z => Subtype.ext (hj 0 t z),
    fun t z => Subtype.ext ((hj 1 t z).trans (congrArg (j.app t) (congrArg (g.app t) (r _ _))))⟩

end GLCFoundations.Stairs
