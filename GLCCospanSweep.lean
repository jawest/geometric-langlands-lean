import GLCCospanEncoding
import GLCSpanSubface

/-! # Deformation on the three channels, relative to the empty flag -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan.Terminal
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso sumFilm swapTimes)
open ConeTrack.Lift
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f]
variable {S J : SSet.{u}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

namespace Channels
variable {k T f} (c : Channels k T f (Box n)) (b : Time n)

def sweep : Channels k T f (Box n) :=
  ⟨select b ≫ c.main,mask _ c.w b,mask _ c.v b⟩

theorem sweep_end : c.sweep (SimplexCategory.const _ _ 1) = c := by
  rw [sweep,select_end,Category.id_comp,mask_end,mask_end]

theorem sweep_empty : (c.sweep b).pull (clearBox n) = c.pull (clearBox n) := by
  apply Channels.ext <;> apply NatTrans.ext <;> funext t a
  · exact congrArg (c.main.app t) (select_empty b)
  · exact mask_empty (linearHomComplex k T G) c.w b a.2
  exact mask_empty (linearHomComplex k T G) c.v b a.2

theorem sweep_start : c.sweep (SimplexCategory.const _ _ 0) =
    (c.pull (clearBox n)).sweep (SimplexCategory.const _ _ 0) := by
  rw [sweep,sweep,mask_start,mask_start,mask_start,mask_start]
  apply Channels.ext
  · apply NatTrans.ext
    funext t a
    exact congrArg (c.main.app t) (select_start a)
  · rfl
  rfl

theorem sweep_image (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (c.pull (image θ)).sweep (θ ≫ b) = (c.sweep b).pull (image θ) := by
  dsimp only [sweep,pull]
  rw [mask_natural,mask_natural,← Category.assoc,select_image,Category.assoc]

abbrev ZeroFilm (p : Box n ⊗ I ⟶ PathExtension.space (linearHomComplex k T G)) : Prop :=
  ∀ {t : SimplexCategoryᵒᵖ} {a : (Box n).obj t} {i : V.{u} n}, Through a i → ∀ b : I.{u}.obj t,
    p.app t (a,b) = (0 : (PathExtension.paths (linearHomComplex k T G)).obj t)

def Clean : Prop := ZeroFilm (k := k) (T := T) (G := G) c.w ∧
    ZeroFilm (k := k) (T := T) (G := G) c.v

theorem sweep_clean (h : c.Clean ∨ b = SimplexCategory.const _ _ 0) : (c.sweep b).Clean := by
  rcases h with h|rfl
  · exact ⟨fun e p => mask_through _ _ _ e p (h.1 e p),fun e p => mask_through _ _ _ e p (h.2 e p)⟩
  unfold Clean
  dsimp only [sweep]
  rw [mask_start,mask_start]
  constructor <;> intro t a i e p <;> dsimp only [baseline] <;> rw [lit_through e,contraction_end_apply]

variable (r : Recording k T f (Box n))

theorem ends_w (a : (Box n).obj t) (i : Fin 2) :
    ((r.encode.sweep b).w).app t (a,clock t i) =
      (0 : (PathExtension.paths (linearHomComplex k T G)).obj t) :=
  mask_zero _ _ _ _ _ (congrFun (NatTrans.congr_app (r.encode_w i) t) a)
    (congrFun (NatTrans.congr_app (r.encode_w i) t) (empty n t))

theorem ends_v (a : (Box n).obj t) :
    ((r.encode.sweep b).v).app t (a,clock t 1) =
      (0 : (PathExtension.paths (linearHomComplex k T G)).obj t) :=
  mask_zero _ _ _ _ _ (congrFun (NatTrans.congr_app r.encode_v t) a)
    (congrFun (NatTrans.congr_app r.encode_v t) (empty n t))

theorem R_zero (a : (Box n).obj t) (p : I.{u}.obj t)
    (h : c.v.app t (a,p) = (0 : (PathExtension.paths (linearHomComplex k T G)).obj t)) :
    c.R.app t (a,p) = (0 : (mappingModule k T G).obj t) := by
  change ((EndpointPath.projection (linearHomComplex k T G)).app t).hom (c.v.app t (a,p)) = _
  rw [h,map_zero]

theorem L_zero (a : (Box n).obj t) (p : I.{u}.obj t)
    (h : c.w.app t (a,p) = (0 : (PathExtension.paths (linearHomComplex k T G)).obj t)) :
    c.L.app t (a,p) = (show (mappingModule k T G).obj t from (FiberCone.whisker k T f).app t (c.main.app t a,p)) +
      (show (mappingModule k T G).obj t from c.R.app t (a,p)) := by
  let π := ((EndpointPath.projection (linearHomComplex k T G)).app t).hom
  have e : π (c.w.app t (a,p)) = 0 := by rw [h,map_zero]
  exact congrArg (fun x : (mappingModule k T G).obj t => x +
      (show (mappingModule k T G).obj t from c.R.app t (a,p)))
    ((congrArg (fun y : (mappingModule k T G).obj t => y +
      (show (mappingModule k T G).obj t from (FiberCone.whisker k T f).app t (c.main.app t a,p))) e).trans
      (zero_add _))

theorem middle (a : (Box n).obj t) :
    (r.encode.sweep b).L.app t (a,clock t 0) = (r.encode.sweep b).R.app t (a,clock t 0) := by
  let c := r.encode.sweep b
  have e : (FiberCone.whisker k T f).app t (c.main.app t a,clock t 0) = (0 : (mappingModule k T G).obj t) :=
    congrFun (NatTrans.congr_app (whisker_start k T f) t) (c.main.app t a)
  rw [L_zero _ _ _ (ends_w b r a 0),e,zero_add]

theorem finish (a : (Box n).obj t) :
    (r.encode.sweep b).L.app t (a,clock t 1) =
      (underlyingMap (FiberCone.push k T f)).app t ((r.encode.sweep b).armMap.app t a) := by
  rw [L_zero _ _ _ (ends_w b r a 1),R_zero _ _ _ (ends_v b r a),add_zero]
  exact congrFun (NatTrans.congr_app (whisker_end k T f) t) ((r.encode.sweep b).main.app t a)

end Channels
end GLCFoundations.FiberCone.Cospan.Terminal
