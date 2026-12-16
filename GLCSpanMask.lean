import GLCSpanSelect

/-!
# Switching a lifted path on mixed flags

Use the last row only for graded coordinates, then reconstruct the
simplicial map. At time zero the lift only depends on the empty
subset. At time one the empty-subset prescription agrees with the
original lift, even on simplices meeting both strata.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


open EndpointPath PathExtension SimplicialModule
variable {k : Type u} [Field k] (B : CochainComplex (ModuleCat.{u} k) ℤ)

private abbrev pairSpace := (PathExtension.space B ⊗ PathExtension.space B) ⊗ I

private def choosePath (l : ℕ) (x : pairSpace B _⦋l⦌) : (PathExtension.paths B) _⦋l⦌ :=
  if x.2.down.toOrderHom (Fin.last l) = 1 then x.1.1 else x.1.2

def switchPath : pairSpace B ⟶ PathExtension.space B :=
  realize B (S := pairSpace B) (choosePath B)

theorem switch_dark (u v : (PathExtension.paths B).obj t) :
    (switchPath B).app t ((u,v),clock t 0) = v := by
  let S := PathExtension.space B ⊗ PathExtension.space B
  let snd : S ⟶ PathExtension.space B := {app := fun _ x => x.2, naturality := fun _ _ _ => rfl}
  have e : endpoint S 0 ≫ switchPath B = snd := by
    apply realize_restrict
    intro l x
    rfl
  exact congrFun (NatTrans.congr_app e t) (u,v)

theorem switch_zero (b : I.{u}.obj t) :
    (switchPath B).app t (((0 : (PathExtension.paths B).obj t),0),b) = 0 := by
  let z : I ⟶ pairSpace B := {
    app := fun j a => (((0 : (PathExtension.paths B).obj j),0),a)
    naturality := by
      intro r s θ
      funext a
      exact Prod.ext (Prod.ext (map_zero ((PathExtension.paths B).map θ).hom).symm
        (map_zero ((PathExtension.paths B).map θ).hom).symm) rfl }
  have e : z ≫ switchPath B = zeroOn _ _ := by
    apply realize_restrict
    intro l x
    unfold choosePath
    split <;> rfl
  exact congrFun (NatTrans.congr_app e t) b

variable (w : Box.{u} n ⊗ I ⟶ PathExtension.space B) (b : Time n)
def baseline : Box.{u} n ⊗ I ⟶ PathExtension.space B where
  app t a := (contraction B).app t (w.app t (empty n t,a.2),lit a.1)
  naturality t s θ := by
    funext a
    have h : w.app s (empty n s,I.map θ a.2) = (PathExtension.space B).map θ
        (w.app t (empty n t,a.2)) := congrFun (w.naturality θ) (empty n t,a.2)
    change (contraction B).app s (w.app s (empty n s,I.map θ a.2),_) = _
    rw [h]
    exact congrFun ((contraction B).naturality θ) (w.app t (empty n t,a.2),lit a.1)

private def feed : Box.{u} n ⊗ I ⟶ pairSpace B where
  app t a := ((w.app t a,(baseline B w).app t a),lit ((select b).app t a.1))
  naturality _ _ θ := by
    funext a
    exact Prod.ext (Prod.ext (congrFun (w.naturality θ) a)
      (congrFun ((baseline B w).naturality θ) a)) rfl

def mask := feed B w b ≫ switchPath B

theorem mask_start : mask B w (SimplexCategory.const _ _ 0) = baseline B w := by
  apply NatTrans.ext
  funext t a
  change (switchPath B).app t ((_,_),lit ((select (SimplexCategory.const _ _ 0)).app t a.1)) = _
  rw [select_start,lit_empty,switch_dark]

theorem mask_end : mask B w (SimplexCategory.const _ _ 1) = w := by
  apply realize_restrict
  intro l x
  change (if (lit ((select (SimplexCategory.const _ _ 1)).app _ x.1)).down.toOrderHom (Fin.last l) = 1
    then w.app _ x else (baseline B w).app _ x) = w.app _ x
  rw [select_end]
  obtain ⟨a,b⟩ := x
  split
  · rfl
  next h =>
    obtain rfl := lit_dark a h
    change (contraction B).app _ (_,lit (empty n _)) = _
    rw [lit_empty,contraction_start_apply]

theorem mask_empty (p : I.{u}.obj t) :
    (mask B w b).app t (empty n t,p) = w.app t (empty n t,p) := by
  change (switchPath B).app t ((_,(contraction B).app t (_,lit (empty n t))),
    lit ((select b).app t (empty n t))) = _
  rw [select_empty,lit_empty,switch_dark,contraction_start_apply]

theorem mask_through {a : (Box.{u} n).obj t} {i : V.{u} n} (h : Through a i) (p : I.{u}.obj t)
    (e : w.app t (a,p) = (0 : (PathExtension.paths B).obj t)) :
    (mask B w b).app t (a,p) = (0 : (PathExtension.paths B).obj t) := by
  change (switchPath B).app t ((w.app t (a,p),(contraction B).app t (_,lit a)),_) = _
  rw [e,lit_through h,contraction_end_apply,switch_zero]

theorem mask_zero (a : (Box.{u} n).obj t) (p : I.{u}.obj t)
    (e : w.app t (a,p) = (0 : (PathExtension.paths B).obj t))
    (h : w.app t (empty n t,p) = (0 : (PathExtension.paths B).obj t)) :
    (mask B w b).app t (a,p) = (0 : (PathExtension.paths B).obj t) := by
  change (switchPath B).app t ((w.app t (a,p),(contraction B).app t (w.app t (empty n t,p),_)),_) = _
  rw [e,h,contraction_zero_apply,switch_zero]

theorem image_empty (θ : ⦋m⦌ ⟶ ⦋n⦌) : (image.{u} θ).app t (empty m t) = empty n t := by
  apply OrderHom.ext
  funext r
  exact Set.image_empty _

theorem mask_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    mask B ((image θ ▷ I) ≫ w) (θ ≫ b) = (image θ ▷ I) ≫ mask B w b := by
  apply NatTrans.ext
  funext t a
  change (switchPath B).app t ((_,(contraction B).app t
    (w.app t ((image θ).app t (empty m t),a.2),lit a.1)),lit ((select (θ ≫ b)).app t a.1)) =
    (switchPath B).app t ((_,(contraction B).app t (_,lit ((image θ).app t a.1))),
      lit ((select b).app t ((image θ).app t a.1)))
  have h : (image θ).app t ((select (θ ≫ b)).app t a.1) =
      (select b).app t ((image θ).app t a.1) := congrFun (NatTrans.congr_app (select_image b θ) t) a.1
  rw [image_empty,← h,lit_image,lit_image]
  rfl

end GLCFoundations.CoherentNerve.Span.Under
