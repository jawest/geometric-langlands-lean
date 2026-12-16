import GLCSpanUnroute
/-! # Assembling a coherent join simplex from a compatible arm and interval -/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span
open Corner Right
variable {n m l : ℕ}

variable {i j : V.{u} n} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z T : C} {f : F ⟶ G} {g : F ⟶ Z}



structure Recipe (f : F ⟶ G) (T : C) (n : ℕ) where
  legMap : Family (sHom G T) n
  path : ∀ i : V.{u} n, leg i ⊗ Δ[1] ⟶ sHom F T
  compat : ∀ (i j : V.{u} n) (t : SimplexCategoryᵒᵖ)
    (p : (paths (old i) (old j)).obj t) (a : (leg j).obj t) (b : (Δ[1] : SSet.{u}).obj t),
    (path i).app t (Right.join p a,b) = (path j).app t (a,b)
  finish : ∀ (i : V.{u} n) (t : SimplexCategoryᵒᵖ) (a : (leg i).obj t),
    (path i).app t (a,clock t 1) = (sHomComp F G T).app t
      ((eHomEquiv SSet f).app t PUnit.unit,(legMap.maps i).app t a)

namespace Recipe
variable (R : Recipe f T n)

private def obj (F G T : C) (x : V.{u} (n+2)) : C :=
  Fin.cases F (Fin.cases G (fun _ => T)) x.down

private def fixed {X Y : C} {S : SSet.{u}} (f : X ⟶ Y) : S ⟶ sHom X Y :=
  ChosenFiniteProducts.toUnit _ ≫ eHomEquiv SSet f
private def same (T : C) {S : SSet.{u}} : S ⟶ sHom T T :=
  ChosenFiniteProducts.toUnit _ ≫ eId SSet T

private def none {X Y : C} {x y : V.{u} (n+2)} (h : y < x) : paths x y ⟶ sHom X Y where
  app _ a := (not_le_of_gt h (SimplicialThickening.Path.le (a.obj 0))).elim
  naturality _ _ _ := by
    funext a
    exact (not_le_of_gt h (SimplicialThickening.Path.le (a.obj 0))).elim

private def longMap (i : V.{u} n) : paths (src n) (tag i) ⟶ sHom F T where
  app t p := (R.path i).app t (undo p,bit p)
  naturality _ _ θ := by
    funext p
    exact congrFun ((R.path i).naturality θ) (undo p,bit p)

private def shortMap (i : V.{u} n) : paths (mid n) (tag i) ⟶ sHom G T where
  app t p := (R.legMap.maps i).app t (undo p)
  naturality _ _ θ := by
    funext p
    exact congrFun ((R.legMap.maps i).naturality θ) (undo p)

private def maps : ∀ x y : V.{u} (n+2), paths x y ⟶ sHom (obj F G T x) (obj F G T y) :=
  casesV (fun x => ∀ y, paths x y ⟶ sHom (obj F G T x) (obj F G T y))
    (casesV (fun y => paths (src n) y ⟶ sHom F (obj F G T y))
      (same F) (fixed f) R.longMap)
    (casesV (fun y => paths (mid n) y ⟶ sHom G (obj F G T y))
      (none (src_mid.{u} n)) (same G) R.shortMap)
    (fun x => casesV (fun y => paths (tag x) y ⟶ sHom T (obj F G T y))
      (none ((src_mid.{u} n).trans (mid_tag x))) (none (mid_tag x)) (fun _ => same T))

private theorem onLong (a : (leg i).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    (R.maps (src n) (tag i)).app t (route 0 a b) = (R.path i).app t (a,b) := by
  change ((casesV (fun y => paths (src n) y ⟶ sHom F (obj F G T y))
    (same F) (fixed f) R.longMap) (tag i)).app t (route 0 a b) = _
  rw [casesV_tag]
  change (R.path i).app t (undo (route 0 a b),bit (route 0 a b)) = _
  rw [undo_route, bit_route]

private theorem onShort (a : (leg i).obj t) :
    (R.maps (mid n) (tag i)).app t (route 1 a (clock t 0)) = (R.legMap.maps i).app t a := by
  change ((casesV (fun y => paths (mid n) y ⟶ sHom G (obj F G T y))
    (none (src_mid.{u} n)) (same G) R.shortMap) (tag i)).app t (route 1 a (clock t 0)) = _
  rw [casesV_tag]
  change (R.legMap.maps i).app t (undo (route 1 a (clock t 0))) = _
  rw [undo_route]

private theorem onTail (p : (paths (tag i) (tag j)).obj t) :
    (R.maps (tag i) (tag j)).app t p = unit T t := by
  rw [maps, casesV_tag, casesV_tag]
  rfl

private theorem maps_id (x : V.{u} (n+2)) :
    eId SSet (pt x) ≫ R.maps x x = eId SSet (obj F G T x) := by
  obtain rfl|rfl|⟨i,rfl⟩ := cases3 x
  · rfl
  · rfl
  apply NatTrans.ext
  funext t p
  exact R.onTail _

private def assemble : (SimplicialNerve C) _⦋n+2⦌ where
  obj := obj F G T
  map := R.maps
  map_id := R.maps_id
  map_comp x y z := by
    apply NatTrans.ext
    funext t a
    refine comp_of_strict (J := V.{u} (n+2)) _ R.maps R.maps_id x y z t a.1 a.2 ?_
    change ∀ (_ : (show V.{u} (n+2) from x) < y) (_ : (show V.{u} (n+2) from y) < z),
      (R.maps x z).app t (Right.join a.1 a.2) =
        (sHomComp _ _ _).app t ((R.maps x y).app t a.1,(R.maps y z).app t a.2)
    intro h k
    obtain ⟨p,q⟩ := a
    dsimp only
    obtain rfl|rfl|⟨j,rfl⟩ := cases3 y
    · exact (not_lt_of_ge (Fin.zero_le x.down) h).elim
    · obtain rfl|rfl|⟨i,rfl⟩ := cases3 x
      · obtain rfl|rfl|⟨l,rfl⟩ := cases3 z
        · exact (not_lt_of_ge (src_mid.{u} n).le k).elim
        · exact (lt_irrefl _ k).elim
        rw [stem_unique p, ← recover_short q, ← route_end, onLong, onShort]
        exact R.finish _ _ _
      · exact (lt_irrefl _ h).elim
      exact (not_lt_of_ge (mid_tag i).le h).elim
    obtain rfl|rfl|⟨l,rfl⟩ := cases3 z
    · exact (not_lt_of_ge (Fin.zero_le _) k).elim
    · exact (not_lt_of_ge (mid_tag j).le k).elim
    rw [onTail, ← block_unBlock q]
    obtain rfl|rfl|⟨i,rfl⟩ := cases3 x
    · rw [← recover_long p, ← route_join, onLong, onLong, R.compat]
      exact (congrFun (NatTrans.congr_app (e_comp_id SSet F T) t) _).symm
    · rw [← recover_short p, ← route_join, onShort, onShort, R.legMap.prepend]
      exact (congrFun (NatTrans.congr_app (e_comp_id SSet G T) t) _).symm
    rw [onTail,onTail]
    exact (congrFun (NatTrans.congr_app (e_comp_id SSet T T) t) (unit T t)).symm

def build : Side f T n where
  val := R.assemble
  front := (edge_arrow ((SimplicialNerve C).map (base n).op R.assemble)).symm.trans
    (congrArg edge (show arrow ((SimplicialNerve C).map (base n).op R.assemble) = f from
      (eHomEquiv SSet).symm_apply_apply f))
  back := by
    refine nerve_ext (fun _ => rfl) ?_
    intro x y t p
    have aux (x y : V.{u} n) (q : (paths (bump (bump x)) (bump (bump y))).obj t) :
        (R.maps _ _).app t q = unit T t := by
      obtain ⟨i,rfl⟩ : ∃ i, x = flip i := ⟨_,(flip_flip x).symm⟩
      obtain ⟨j,rfl⟩ : ∃ j, y = flip j := ⟨_,(flip_flip y).symm⟩
      exact R.onTail q
    exact aux x y (((SimplicialThickening.functor (act (tailBlock n))).map (pt x) (pt y)).app t p)

theorem arm_build (i : V.{u} n) : arm R.build i = R.legMap.maps i := by
  apply NatTrans.ext
  funext t a
  exact R.onShort a

theorem track_build (i : V.{u} n) : track R.build i = R.path i := by
  apply NatTrans.ext
  funext t a
  exact R.onLong a.1 a.2

end Recipe
end GLCFoundations.CoherentNerve.Span
