import GLCJoinLiftBoundary

/-! # Boundary restriction of simplex cocones lifts every non-final horn -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open SimplicialModule.Boundary

abbrev rim (d : Δ[p] ⟶ S) := restrict (∂Δ[p]).ι (d := d) rfl

variable {i : Fin (n+2)} {d : Δ[p] ⟶ S} (w : Horn (under d) i)

theorem pack_horn (x : S.obj (op (block p (n+1))))
    (h : ∀ j, S.map (parameter w j).inc.op x = (parameter w j).value) :
    ∃ z : (under d) _⦋n+1⦌, w.Matches z ∧ read (n := n+1) (d := d) z = x := by
  obtain ⟨k⟩ : Nonempty (Kept i) := by
    by_cases e : (0 : Fin (n+2)) = i
    · exact ⟨Fin.last (n+1),fun g => Fin.last_pos.ne (e.trans g.symm)⟩
    exact ⟨0,e⟩
  have q := read_base (n := n) (d := d) (w.face k)
  have e : read (n := n) (d := d) (w.face k) =
      S.map (both (𝟙 ⦋p⦌) (SimplexCategory.δ k.val)).op x := (h k).symm
  rw [e,← FunctorToTypes.map_comp_apply,← op_comp,front_both,Category.id_comp] at q
  refine ⟨pack d (n := n+1) x q,fun j => ?_,read_pack _ _ _⟩
  apply read_inj (d := d) (n := n)
  change read (ConeData.pull (SimplexCategory.δ j.val) (pack d x q)) = _
  rw [read_pull,read_pack]
  exact h j

theorem empty_ext {d' : Δ[0] ⟶ S} {a b : ConeData ((∂Δ[0]).ι ≫ (d' : Δ[0] ⟶ S)) n}
    (e : a.tip = b.tip) : a = b := by
  apply ConeData.ext e
  apply NatTrans.ext
  funext t x
  exfalso
  apply x.property
  exact fun j => ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩

theorem rim_ext {d : Δ[p+1] ⟶ S} {a b : ConeData ((∂Δ[p+1]).ι ≫ d) n}
    (e : ∀ j, a.cells.app _ (face j) = b.cells.app _ (face j)) : a = b := by
  have h := SimplicialModule.Boundary.hom_ext a.cells b.cells e
  apply ConeData.ext _ h
  have v : fixed _ a.tip = fixed (∂Δ[p+1] : SSet.{u}) b.tip := by
    rw [← a.tail,← b.tail,h]
  exact congrFun (NatTrans.congr_app v _) (face 0)

/-- In the mixed simplex the missing index is p+1+i. It is strictly
internal even for i=0, and the statement includes edge lifting. -/
theorem before_last [SSet.Quasicategory S] (d : Δ[p] ⟶ S) : BeforeLast (rim d) := by
  intro n i hi w y h
  cases p with
  | zero =>
    obtain ⟨x,hx,hy⟩ := joined (p := 0) hi (emptyFace y) (parameter w)
      (fun j s => (separated j s).ne') (parameter_omits w)
      (fun a b e => (e (Subsingleton.elim (α := Fin 1) a b)).elim)
      (empty_cross y w h) (parameter_meet w)
    obtain ⟨z,hz,rfl⟩ := pack_horn w x hy
    exact ⟨z,hz,empty_ext (d' := d) ((read_tip (n := n+1) (d := d) z).symm.trans (hx 0))⟩
  | succ p =>
    obtain ⟨x,hx,hy⟩ := joined (p := p+1) hi (leading y) (parameter w)
      (leading_omits y) (parameter_omits w) (leading_meet y) (cross y w h) (parameter_meet w)
    obtain ⟨z,hz,rfl⟩ := pack_horn w x hy
    exact ⟨z,hz,rim_ext (d := d) (fun j => (read_face (x := z) (n := n+1) (d := d) j).symm.trans (hx j))⟩

theorem restriction_lift [SSet.Quasicategory S] (d : Δ[p] ⟶ S) (hi : i < Fin.last (n+1)) :
    HasLiftingProperty (Λ[n+1,i]).ι (rim d) :=
  BeforeLast.horn (before_last d) hi

end GLCFoundations.CoherentNerve.Cocones.Lifting
