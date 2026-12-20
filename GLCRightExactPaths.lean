import GLCLiftWindowTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}



theorem bounded (x : (paths i j).nonDegenerate m) : m ≤ (Set.univ : Set (V.{u} n)).ncard := by
  have fin (s : Set (V.{u} n)) : s.Finite := Set.toFinite _
  let b := (Set.univ : Set (V.{u} n)).ncard
  have sub (a d : Fin (m+1)) (e : a ≤ d) : (x.val.obj a).I ⊆ (x.val.obj d).I :=
    (x.val.map (homOfLE e)).down.down
  let h : ⦋m⦌ ⟶ ⦋b⦌ := SimplexCategory.mkHom
    ⟨fun a => ⟨(x.val.obj a).I.ncard,Nat.lt_succ_of_le (Set.ncard_le_ncard (Set.subset_univ _) (fin _))⟩,
     fun a d e => Set.ncard_le_ncard (sub a d e) (fin _)⟩
  have eq (a d : Fin (m+1)) (e : h.toOrderHom a = h.toOrderHom d) :
      (x.val.obj a).I = (x.val.obj d).I := by
    have w : (x.val.obj a).I.ncard = (x.val.obj d).I.ncard := congrArg Fin.val e
    rcases le_total a d with r|r
    · exact Set.eq_of_subset_of_ncard_le (sub a d r) w.ge (fin _)
    exact (Set.eq_of_subset_of_ncard_le (sub d a r) w.le (fin _)).symm
  let s := factorThruImage h
  haveI : Epi s := by unfold s;infer_instance
  obtain ⟨r,hr,_⟩ := Cylinder.Cell.section_at (t := op ⦋m⦌)
    (n := (Limits.image h).len) (θ := s) (SimplexCategory.epi_iff_surjective.mp inferInstance) 0
  have t : s ≫ r ≫ h = h := by
    calc
      _ = s ≫ r ≫ s ≫ Limits.image.ι h := by rw [show s ≫ Limits.image.ι h = h from Limits.image.fac h]
      _ = h := by rw [← assoc r,hr,id_comp];exact Limits.image.fac h
  apply le_of_not_gt
  intro z
  apply x.property
  refine ⟨_,lt_of_le_of_lt (SimplexCategory.len_le_of_mono (f := Limits.image.ι h) inferInstance) z,
    s,(paths i j).map r.op x.val,?_⟩
  apply flags_ext
  intro a
  exact eq _ a (congrArg (fun l : ⦋m⦌ ⟶ ⦋b⦌ => l.toOrderHom a) t)

theorem finite_paths (i j : V.{u} n) : Finite (Cell (paths i j)) := by
  let B := Σ m : Fin ((Set.univ : Set (V.{u} n)).ncard+1), Fin (m.val+1) → Set (V.{u} n)
  let g (v : Cell (paths i j)) : B :=
    ⟨⟨v.1,Nat.lt_succ_of_le (bounded v.2)⟩,fun a => (v.2.val.obj a).I⟩
  apply Finite.of_injective g
  rintro ⟨p,x⟩ ⟨q,y⟩ e
  have r : p = q := congrArg (fun u : B => u.1.val) e
  subst q
  have t : (fun a => (x.val.obj a).I) = (fun a => (y.val.obj a).I) :=
    eq_of_heq (Sigma.mk.inj e).2
  exact congrArg (Sigma.mk _) (Subtype.ext (flags_ext (congrFun t)))

theorem finite_leg (i : V.{u} n) : Finite (Cell (Right.leg i)) :=
  finite_paths _ _


end GLCFoundations.RightExact
