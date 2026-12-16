import GLCMappingKan

/-!
# Relative Kan fillers from positive normalized surjectivity

Fill the horn in the source first. The error downstairs has at most
one nonzero face. Move this face to position zero using degeneracies,
lift the normalized error, and undo the moves. This works also for
outer horns and makes no assumption on the map of vertices.
-/

open CategoryTheory Simplicial Opposite
open scoped SSet.modelCategoryQuillen
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.SimplicialModule

variable {k : Type u} [Field k] {X Y : SimplicialObject (ModuleCat.{u} k)}
variable {n : ℕ}

def Supported (X : SimplicialObject (ModuleCat.{u} k))
    (r : Fin (n + 2)) (x : X _⦋n + 1⦌) : Prop :=
  ∀ j : Fin (n + 2), j ≠ r → (X.δ j).hom x = 0

private def move (X : SimplicialObject (ModuleCat.{u} k))
    (i : Fin (n + 1)) (r : Fin (n + 2)) (x : X _⦋n + 1⦌) : X _⦋n + 1⦌ :=
  x - (X.σ i).hom ((X.δ r).hom x)

private theorem move_support {i : Fin (n + 1)} {r s : Fin (n + 2)}
    (e : (r = i.succ ∧ s = i.castSucc) ∨ (r = i.castSucc ∧ s = i.succ))
    {x : X _⦋n + 1⦌} (hx : Supported X r x) :
    Supported X s (move X i r x) := by
  have hr : r = i.castSucc ∨ r = i.succ := by tauto
  intro j hj
  rw [move, map_sub, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  by_cases h : j = r
  · subst j
    have he : X.σ i ≫ X.δ r = 𝟙 _ := hr.elim (X.δ_comp_σ_self' (i := i))
      (X.δ_comp_σ_succ' (i := i))
    rw [he, ModuleCat.hom_id, LinearMap.id_apply, sub_self]
  obtain ⟨b, hb⟩ := avoid hr (j := j) (by rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    (by rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
  have he : X.δ r ≫ X.σ i ≫ X.δ j = X.δ j ≫ X.map b.op := by
    unfold SimplicialObject.δ SimplicialObject.σ
    rw [← X.map_comp, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, ← op_comp, hb]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, he, ModuleCat.hom_comp,
    LinearMap.comp_apply, hx _ h, map_zero, sub_zero]

private theorem undo (i : Fin (n + 1)) {x : X _⦋n + 1⦌} (hx : Supported X i.succ x) :
    move X i i.castSucc (move X i i.succ x) = x := by
  have e : (X.δ i.castSucc).hom ((X.σ i).hom ((X.δ i.succ).hom x)) = (X.δ i.succ).hom x :=
    congrArg (fun f => ModuleCat.Hom.hom f ((X.δ i.succ).hom x)) (X.δ_comp_σ_self (i := i))
  rw [move, move, map_sub, hx i.castSucc (Fin.castSucc_lt_succ i).ne, e, zero_sub, map_neg,
    sub_neg_eq_add, sub_add_cancel]

variable (p : X ⟶ Y)

private theorem map_move (i : Fin (n + 1)) (r : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    (p.app (op ⦋n + 1⦌)).hom (move X i r x) =
      move Y i r ((p.app (op ⦋n + 1⦌)).hom x) := by
  have h : X.δ r ≫ X.σ i ≫ p.app _ = p.app _ ≫ Y.δ r ≫ Y.σ i := by
    unfold SimplicialObject.δ SimplicialObject.σ
    rw [p.naturality, ← Category.assoc, p.naturality, Category.assoc]
  rw [move, move, map_sub]
  exact congrArg (_ - ·) (congrArg (fun f => ModuleCat.Hom.hom f x) h)

/-- A missing-face correction in any position is equivalent to a
normalized correction in the same degree. -/
theorem lift_supported (hp : Function.Surjective ((Abelian.DoldKan.N.map p).f (n + 1)).hom)
    (r : Fin (n + 2)) (y : Y _⦋n + 1⦌) (hy : Supported Y r y) :
    ∃ x : X _⦋n + 1⦌, (p.app (op ⦋n + 1⦌)).hom x = y ∧ Supported X r x := by
  induction r using Fin.induction generalizing y with
  | zero =>
    obtain ⟨x, hx, h⟩ := Moore.lift_normalized p n hp y (fun i => hy i.succ i.succ_ne_zero)
    refine ⟨x, hx, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact h i
  | succ i ih =>
    obtain ⟨x, hx, h⟩ := ih (move Y i i.succ y) (move_support (Or.inl ⟨rfl, rfl⟩) hy)
    refine ⟨move X i i.castSucc x, ?_, move_support (Or.inr ⟨rfl, rfl⟩) h⟩
    rw [map_move, hx, undo i hy]

/-- Lift a specified simplex, retaining all the prescribed faces. -/
theorem relative_filler (hp : Function.Surjective ((Abelian.DoldKan.N.map p).f (n + 1)).hom)
    (r : Fin (n + 2)) (x : Fin (n + 2) → X _⦋n⦌) (hx : Compatible X r x)
    (y : Y _⦋n + 1⦌) (hy : ∀ j, j ≠ r → (p.app (op ⦋n⦌)).hom (x j) = (Y.δ j).hom y) :
    ∃ z : X _⦋n + 1⦌, (p.app (op ⦋n + 1⦌)).hom z = y ∧
      ∀ j, j ≠ r → (X.δ j).hom z = x j := by
  let z := fill X r x
  have h : Supported Y r (y - (p.app (op ⦋n + 1⦌)).hom z) := by
    intro j hj
    have e : p.app _ ≫ Y.δ j = X.δ j ≫ p.app _ := (p.naturality _).symm
    rw [map_sub, ← LinearMap.comp_apply,
      ← ModuleCat.hom_comp, e, ModuleCat.hom_comp, LinearMap.comp_apply,
      show (X.δ j).hom z = x j from fill_face X r x hx j hj, hy j hj, sub_self]
  obtain ⟨w, hw, hw'⟩ := lift_supported p hp r _ h
  refine ⟨w + z, by rw [map_add, hw, sub_add_cancel], ?_⟩
  intro j hj
  rw [map_add, hw' j hj, zero_add]
  exact fill_face X r x hx j hj

abbrev underlyingMap : underlying X ⟶ underlying Y :=
  CategoryTheory.whiskerRight p (forget (ModuleCat k))

theorem horn_lift (hp : Function.Surjective ((Abelian.DoldKan.N.map p).f (n + 1)).hom)
    (r : Fin (n + 2)) (a : (Λ[n + 1, r] : SSet) ⟶ underlying X)
    (b : Δ[n + 1] ⟶ underlying Y) (sq : CommSq a Λ[n + 1, r].ι (underlyingMap p) b) :
    ∃ l : Δ[n + 1] ⟶ underlying X, Λ[n + 1, r].ι ≫ l = a ∧ l ≫ underlyingMap p = b := by
  obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  have e (j : Fin (n + 2)) (hj : j ≠ r) :
      (p.app (op ⦋n⦌)).hom (hornFaces X r a j) = (Y.δ j).hom y := by
    rw [← hornFaces_restrict Y r y j hj, hornFaces, hornFaces, dif_pos hj, dif_pos hj]
    exact congrFun (NatTrans.congr_app sq.w _) (SSet.horn.face r j hj)
  obtain ⟨z, hz, h⟩ := relative_filler p hp r _ (hornFaces_compatible X r a) y e
  refine ⟨SSet.yonedaEquiv.symm z, ?_, ?_⟩
  · apply SSet.horn.hom_ext
    intro j hj
    have he := (hornFaces_restrict X r z j hj).trans (h j hj)
    rwa [hornFaces, hornFaces, dif_pos hj, dif_pos hj] at he
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
    exact hz

open SSet.modelCategoryQuillen in
theorem fibration_of_moore_surjective
    (hp : ∀ n : ℕ, Function.Surjective ((Abelian.DoldKan.N.map p).f (n + 1)).hom) :
    HomotopicalAlgebra.Fibration (underlyingMap p) := by
  rw [fibration_iff]
  intro U V f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨m, ⟨i⟩⟩ := hf
  constructor
  intro a b sq
  obtain ⟨l, hl, hl'⟩ := horn_lift p (hp m) i a b sq
  exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩

end GLCFoundations.SimplicialModule
