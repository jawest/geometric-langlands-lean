import GLCDiscardDisk

/-! Enriched direct sums with a strictly removable zero summand. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
  SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FullFinal.TerminalRow.Mixed
open CoherentNerve FieldStages.Weights
open scoped FieldStages.Weights ZeroObject
open Discard (constAt comp triple plus strict_pair first_id add_const add_comp comp_add
  left_zero right_zero plus_map comp_map const_map)
variable {X Y Z P Q R A B : Ch ℚ} {t : SimplexCategoryᵒᵖ}

/-- The choice of biproduct matters for equality of restricted diagrams. -/
structure SumData (X P : Ch ℚ) where
  obj : Ch ℚ
  i : X ⟶ obj
  j : P ⟶ obj
  p : obj ⟶ X
  q : obj ⟶ P
  ip : i ≫ p = 𝟙 X
  jq : j ≫ q = 𝟙 P
  iq : i ≫ q = 0
  jp : j ≫ p = 0
  total : p ≫ i + q ≫ j = 𝟙 obj

theorem last_id (x : (sHom X Y).obj t) :
    comp x (constAt (𝟙 Y) t) = x := by
  rw [constAt,eHomEquiv_id]
  exact congrFun (NatTrans.congr_app (e_comp_id SSet X Y) t) x

theorem add0 (x : (sHom X Y).obj t) : plus x (constAt (0 : X ⟶ Y) t) = x := by
  have h : (show Discard.Val X Y t from constAt (0 : X ⟶ Y) t) = 0 := by
    apply add_left_cancel (a := (show Discard.Val X Y t from constAt (0 : X ⟶ Y) t))
    rw [add_zero]
    change plus (constAt (0 : X ⟶ Y) t) (constAt 0 t) = _
    rw [add_const,add_zero]
  exact (congrArg (fun y : Discard.Val X Y t => (show Discard.Val X Y t from x) + y) h).trans
    (add_zero _)

theorem zeroPlus (x : (sHom X Y).obj t) : plus (constAt (0 : X ⟶ Y) t) x = x :=
  (add_comm (show Discard.Val X Y t from constAt (0 : X ⟶ Y) t) x).trans (add0 x)

def pad (a : A ⟶ X) (x : (sHom X Y).obj t) (b : Y ⟶ B) : (sHom A B).obj t :=
  comp (constAt a t) (comp x (constAt b t))

theorem pad_comp (a : A ⟶ X) (b : Y ⟶ P) (c : P ⟶ Y) (d : Z ⟶ B)
    (e : b ≫ c = 𝟙 Y) (x : (sHom X Y).obj t) (y : (sHom Y Z).obj t) :
    comp (pad a x b) (pad c y d) = pad a (comp x y) d := by
  rw [pad,pad,triple,triple,← triple (constAt b _),strict_pair,e,first_id,pad,triple x]

theorem pad_cross (a : A ⟶ X) (b : Y ⟶ P) (c : P ⟶ Q) (d : Z ⟶ B)
    (e : b ≫ c = 0) (x : (sHom X Y).obj t) (y : (sHom Q Z).obj t) :
    comp (pad a x b) (pad c y d) = constAt 0 t := by
  rw [pad,pad,triple,triple,← triple (constAt b _),strict_pair,e,left_zero,right_zero,right_zero]

def diag (U : SumData X P) (V : SumData Y Q)
    (x : (sHom X Y).obj t) (y : (sHom P Q).obj t) : (sHom U.obj V.obj).obj t :=
  plus (pad U.p x V.i) (pad U.q y V.j)

theorem diag_id (U : SumData X P) :
    diag U U (constAt (𝟙 X) t) (constAt (𝟙 P) t) = constAt (𝟙 U.obj) t := by
  rw [diag,pad,pad,first_id,first_id,strict_pair,strict_pair,add_const,U.total]

theorem diag_comp (U : SumData X P) (V : SumData Y Q) (W : SumData Z R)
    (x : (sHom X Y).obj t) (y : (sHom P Q).obj t)
    (x' : (sHom Y Z).obj t) (y' : (sHom Q R).obj t) :
    diag U W (comp x x') (comp y y') = comp (diag U V x y) (diag V W x' y') := by
  rw [diag,diag,diag,add_comp,comp_add,comp_add,
    pad_comp _ _ _ _ V.ip,pad_comp _ _ _ _ V.jq,
    pad_cross _ _ _ _ V.iq,pad_cross _ _ _ _ V.jp,add0,zeroPlus]

theorem diag_map (U : SumData X P) (V : SumData Y Q)
    (x : (sHom X Y).obj t) (y : (sHom P Q).obj t) {r} (θ : t ⟶ r) :
    (sHom U.obj V.obj).map θ (diag U V x y) =
      diag U V ((sHom X Y).map θ x) ((sHom P Q).map θ y) := by
  simp only [diag,pad,plus_map,Discard.comp_map,const_map]

theorem right_read (U : SumData X P) (V : SumData Y Q)
    (x : (sHom X Y).obj t) (y : (sHom P Q).obj t) :
    pad U.j (diag U V x y) V.q = y := by
  rw [pad,diag,add_comp,comp_add,pad,pad,triple (constAt U.p _),triple (constAt U.q _),
    ← triple (constAt U.j _),strict_pair,U.jp,
    ← triple (constAt U.j _),strict_pair,U.jq,first_id,left_zero,zeroPlus,
    triple,strict_pair,V.jq,last_id]

end GLCFoundations.FullFinal.TerminalRow.Mixed
