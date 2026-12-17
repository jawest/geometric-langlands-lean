import GLCBKContraction

/-! # Naturality in the target of the mapping modules -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {k : Type u} [Field k] (T X : CochainComplex (ModuleCat.{u} k) ℤ)
variable {m n t : SimplexCategoryᵒᵖ}

variable {B : CochainComplex (ModuleCat.{u} k) ℤ} (f : T ⟶ B)

def postStages : spaces T X ⟶ spaces B X :=
  whiskerRight (whiskerLeft (stages X).op (Outgoing.post T f)) (forgetToSSet k)

abbrev postWhole : whole T X ⟶ whole B X :=
  underlyingMap (FiberCone.push k (model X) f)

abbrev postCell (j : vectors X) : coord T X j ⟶ coord B X j :=
  underlyingMap (FiberCone.push k (cell X j) f)

theorem stage_square (s : Idx X) :
    (strictCone T X).π.app s ≫ (postStages T X f).app s =
      postWhole T X f ≫ (strictCone B X).π.app s := by
  change underlyingMap ((maps T).map (Mapping.inc X s.unop).op) ≫ _ =
    _ ≫ underlyingMap ((maps B).map (Mapping.inc X s.unop).op)
  rw [maps_restrict,maps_restrict]
  exact congrArg (fun a => underlyingMap a) (interchange T f (Mapping.inc X s.unop)).symm

theorem forward_natural : forward T X ≫ change (postStages T X f) =
    postWhole T X f ≫ forward B X :=
  augment_natural (strictCone T X) (strictCone B X) (postStages T X f) (postWhole T X f)
    (stage_square T X f)

theorem part_post (s : Idx X) (j : s.unop) :
    (postStages T X f).app s ≫ part B X s j =
      part T X s j ≫ postCell T X f j.val :=
  by
    have r : (strictCone T X).π.app s ≫ part T X s j ≫ postCell T X f j.val =
        postWhole T X f ≫ proj B X j.val := by
      rw [← assoc,part_inc]
      exact congrArg (fun a => underlyingMap a) (interchange T f (attach X j.val)).symm
    have e : (strictCone T X).π.app s ≫ (postStages T X f).app s ≫ part B X s j =
        (strictCone T X).π.app s ≫ part T X s j ≫ postCell T X f j.val := by
      rw [← assoc,stage_square,assoc,part_inc,r]
    let b := underlyingMap (restrict k T (Mapping.cut X s.unop))
    have l : b ≫ (strictCone T X).π.app s = 𝟙 _ := by
      change b ≫ underlyingMap ((maps T).map (Mapping.inc X s.unop).op) = _
      rw [maps_restrict]
      exact congrArg (fun a => underlyingMap a) (stage_split T X s.unop)
    have t := congrArg (fun u => b ≫ u) e
    dsimp only at t
    rw [← assoc b,l,id_comp,← assoc b,l,id_comp] at t
    exact t

theorem read_change {P : Idx X ⥤ SSet.{u}} (x : P ⟶ spaces T X) (j : vectors X) :
    read B X (x ≫ postStages T X f) j = read T X x j ≫ postCell T X f j := by
  let s := atom X j
  let l := member X j
  exact (assoc (x.app s) ((postStages T X f).app s) (part B X s l)).trans
    ((congrArg (fun u => x.app s ≫ u) (part_post T X f s l)).trans
      (assoc (x.app s) (part T X s l) (postCell T X f j)).symm)

theorem get_change (x : (total T X).obj n) (j : vectors X) :
    get B X ((change (postStages T X f)).app n x) j =
      get T X x j ≫ postCell T X f j := by
  exact read_change T X f (P := domain (Idx X) n) x j

theorem back_natural :
    change (postStages T X f) ≫ back B X = back T X ≫ postWhole T X f := by
  apply NatTrans.ext
  funext n x
  apply proj_ext B X
  intro j
  have e : postWhole T X f ≫ proj B X j = proj T X j ≫ postCell T X f j :=
    congrArg (fun a => underlyingMap a) (interchange T f (attach X j))
  change (proj B X j).app n ((back B X).app n ((change (postStages T X f)).app n x)) =
    (postWhole T X f ≫ proj B X j).app n ((back T X).app n x)
  rw [back_proj,value,get_change,e]
  exact congrArg ((postCell T X f j).app n) (back_proj T X x j).symm

theorem move_change (x : (total T X).obj n) (τ : time.{u} n) :
    (change (postStages T X f)).app n (move T X x τ) =
      move B X ((change (postStages T X f)).app n x) τ := by
  apply get_ext B X
  intro j
  rw [get_change,get_move,get_move,get_change,assoc]

theorem param_ext {S V : SSet.{u}} (p : S ⟶ V)
    (g : S ⊗ Δ[1] ⟶ S) (h : V ⊗ Δ[1] ⟶ V)
    (w : ∀ n (x : S.obj n) (t : time.{u} n), p.app n (g.app n (x,t)) = h.app n (p.app n x,t)) :
    g ≫ p = (p ▷ (Δ[1] : SSet.{u})) ≫ h :=
  NatTrans.ext (funext fun n => funext fun a => w n a.1 a.2)

theorem cylinder_natural :
    cylinder T X ≫ change (postStages T X f) =
      (change (postStages T X f) ▷ (Δ[1] : SSet.{u})) ≫ cylinder B X :=
  param_ext (change (postStages T X f)) (cylinder T X) (cylinder B X)
    (fun _ x τ => move_change T X f x τ)

end GLCFoundations.FieldStages.BK
