import GLCSweepValues
/-! # Composing in either pure block of a mixed path -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

theorem lift_path {x y : V.{u} q} (f : V.{u} q →o V.{u} p)
    (e : ∀ a b, f a ≤ f b → a ≤ b) (a : (paths (f x) (f y)).obj t)
    (h : ∀ z, f x ≤ z → z ≤ f y → ∃ w, z = f w) :
    ∃ b : (paths x y).obj t,
      ((SimplicialThickening.functor f).map (pt x) (pt y)).app t b = a := by
  let b : (paths x y).obj t := {
    obj r := {
      I := {w | f w ∈ (a.obj r).I}
      left := (a.obj r).left
      right := (a.obj r).right
      left_le := fun w hw => e x w ((a.obj r).left_le _ hw)
      le_right := fun w hw => e w y ((a.obj r).le_right _ hw) }
    map g := ⟨⟨fun _ hw => (a.map g).1.1 hw⟩⟩
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }
  refine ⟨b,flags_ext fun r => ?_⟩
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  intro hz
  obtain ⟨w,rfl⟩ := h z ((a.obj r).left_le _ hz) ((a.obj r).le_right _ hz)
  exact ⟨w,hz,rfl⟩

theorem pure_left (a : (paths (L n i) (L n i')).obj t) :
    Right.move (src T X c d i) (src T X c d i')
      (((cell T X c d).map (pt (L n i)) (pt (L n i'))).app t a) = baseValue X d a := by
  obtain ⟨b,rfl⟩ := lift_path (act (front p n)) (fun _ _ => L_le.mp) a
    (fun z _ h => (split z).resolve_right (by rintro ⟨w,rfl⟩; exact not_lt_of_ge h (sep _ _)))
  exact Span.same_val (x := i) (y := i') (pureL T X c d) (src T X c d _) (src T X c d _) rfl rfl b

theorem pure_right (a : (paths (R p j) (R p j')).obj t) :
    Right.move (dst T X c d j) (dst T X c d j')
      (((cell T X c d).map (pt (R p j)) (pt (R p j'))).app t a) = unit T t := by
  obtain ⟨b,rfl⟩ := lift_path (act (back p n)) (fun _ _ => R_le.mp) a
    (fun z h _ => (split z).resolve_left (by rintro ⟨w,rfl⟩; exact not_lt_of_ge h (sep _ _)))
  exact Span.same_val (x := j) (y := j') (pureR T X c d) (dst T X c d _) (dst T X c d _) rfl rfl b

set_option maxHeartbeats 550000 in
theorem read_tail (a : (cross i j).obj t) (b : (paths (R p j) (R p j')).obj t) :
    read T X c d (Right.join a b) = read T X c d a := by
  let u := cell T X c d
  have h := congrFun (NatTrans.congr_app (u.map_comp (pt (L n i)) (pt (R p j)) (pt (R p j'))) t) (a,b)
  change (u.map _ _).app t (Right.join a b) =
    (sHomComp _ _ _).app t ((u.map _ _).app t a,(u.map _ _).app t b) at h
  dsimp only [u] at h
  erw [read,h,move_comp _ (dst T X c d j),pure_right]
  exact congrFun (NatTrans.congr_app (e_comp_id SSet (stage X d i) T) t) (read T X c d a)

set_option maxHeartbeats 550000 in
theorem read_base (b : (paths (L n i') (L n i)).obj t) (a : (cross i j).obj t)
    (f : atStage X d i' ⟶ atStage X d i) :
    read T X c d (Right.join b a) =
      ((BK.spaces T X).map f.op).app t (read T X c d a) := by
  let u := cell T X c d
  have h := congrFun (NatTrans.congr_app (u.map_comp (pt (L n i')) (pt (L n i)) (pt (R p j))) t) (b,a)
  change (u.map _ _).app t (Right.join b a) =
    (sHomComp _ _ _).app t ((u.map _ _).app t b,(u.map _ _).app t a) at h
  change _ = (underlyingMap ((Outgoing.maps T).map ((stages X).map f).op)).app t _
  dsimp only [u] at h
  erw [read,h,move_comp _ (src T X c d i),pure_left,baseValue,Subsingleton.elim (arrow X d b) f,
    Outgoing.maps_restrict,← ConeTrack.precomposition]
  rfl

end GLCFoundations.FieldStages.Weights.Sweep
