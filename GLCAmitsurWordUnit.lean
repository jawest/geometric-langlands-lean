import GLCAmitsurWordAssoc
import GLCAmitsurCupCompare

/-! The identity is supported on empty words, where it is
the actual stage identity. It is a closed two-sided unit on all
cochains, including those outside the embedded strict image. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWordDG
open GLCAmitsurWord GLCAmitsurCup GLCAmitsurBarCycles
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}



theorem diagonal_support (f : X ⟶ Y) : Supported 0 (diagonal f) :=
  fun _ _ h => dif_neg (by omega)

theorem diagonal_slot (B : Type u) [CommRing B] [Algebra A B] (X : Complex A)
    (a : i ⟶ j) : diagonal ((diagramOf B X).map a) ∈
      along (tensorActions B X) (tensorActions B X) a := by
  rw [along_iff]
  intro c m n
  by_cases e : m = n
  · subst n
    rw [diagonal_apply]
    exact HomologicalComplex.congr_hom ((tensorActions B X).natural a c) m
  · simp [diagonal,e]

def identity (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) :
    productPart B X X 0 := ⟨liftV B (diagonal (𝟙 X)), vertex_ok (diagonal_support _)⟩

theorem empty (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) (i : SimplexCategory) :
    (identity B X).val i i (nil i) = diagonal (𝟙 (stage B X i)) := by
  have e : diagonal (𝟙 (stage B X i)) ∈ along (tensorActions B X) (tensorActions B X) (𝟙 i) := by
    rw [along_iff]
    intro c m n
    rw [change_id]
    by_cases u : m = n
    · subst n
      rw [diagonal_apply,HomologicalComplex.id_f,Category.id_comp,Category.comp_id]
    · simp [diagonal,u]
  apply along_ext _ ((identity B X).property.1 i i (nil i)) e
  intro m n
  have h := congrFun (congrFun (liftV_nil B (diagonal (𝟙 X)) i) m) n
  refine h.trans ?_
  change diagonal (𝟙 X) m n ≫ gen B X i n = _
  by_cases u : m = n
  · subst n
    rw [diagonal_apply,diagonal_apply,HomologicalComplex.id_f,HomologicalComplex.id_f,
      Category.id_comp,Category.comp_id]
  · simp [diagonal,u]

theorem positive (B : Type u) [CommRing B] [Algebra A B] (X : Complex A)
    (a : i ⟶ j) (w : Word j k) : (identity B X).val i k (cons a w) = 0 :=
  liftV_cons B _ _ _

theorem closed (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) :
    productStep B X X 0 (identity B X) = 0 := by
  let e : strictPart X X 0 := ⟨diagonal (𝟙 X),diagonal_support _⟩
  have h : strictStep X X 0 e = 0 := by
    apply (strict_closed_iff e).mpr
    refine ⟨𝟙 X,rfl,?_⟩
    intro f hf
    apply HomologicalComplex.hom_ext
    intro m
    change diagonal f = diagonal (𝟙 X) at hf
    rw [← diagonal_apply f m,hf,diagonal_apply]
  have z : vertical (oddD 0) (diagonal (𝟙 X)) = 0 := congrArg Subtype.val h
  apply Subtype.ext
  change mapD (oddD 0) (extendRows (atVertices B (diagonal (𝟙 X)))) = 0
  rw [mapD, read_extend, vertex_total,z]
  exact map_zero (extendL.comp (vertexL B))

theorem dot_id {q : ℤ} {x : Entries X Y} (h : Supported q x) :
    dot q x (diagonal (𝟙 Y)) = x := by
  funext m n
  rw [dot]
  by_cases e : (m+q).toNat = n
  · subst n
    rw [diagonal_apply,HomologicalComplex.id_f,Category.comp_id]
  · rw [diagonal,dif_neg e,Limits.comp_zero,h m n (by omega)]

theorem id_dot (x : Entries X Y) : dot 0 (diagonal (𝟙 X)) x = x := by
  funext m n
  rw [dot,show ((m:ℤ)+0).toNat = m by omega,diagonal_apply,HomologicalComplex.id_f,Category.id_comp]

theorem cuts_id {q : ℤ} {x : Row B X Y i} (hx : Fits q x) (w : Word i j) :
    cuts false (identity B Y).val q x j w = x j w := by
  induction w generalizing q with
  | nil i =>
    rw [cuts,empty]
    exact dot_id (by simpa [len] using hx i (nil i))
  | cons a w ih =>
    rw [cuts,positive,dot_zero,zero_add]
    exact ih (prefix_fits hx a)

theorem left_id {q : ℤ} (x : productPart B X Y q) :
    (convolution B X Y Y 0 q (identity B Y) x).val = x.val := by
  funext i j w
  exact cuts_id (x := x.val i) (x.property.2.2 i) w

theorem right_id {q : ℤ} (x : productPart B X Y q) :
    (convolution B X X Y q 0 x (identity B X)).val = x.val := by
  funext i j w
  change cuts (oddD q) x.val 0 ((identity B X).val i) j w = _
  cases w with
  | nil => rw [cuts,empty,id_dot]
  | cons a w =>
    have h : prefixRow a ((identity B X).val i) = 0 := by funext j w; exact positive B X a w
    simp [cuts,empty,id_dot,h,cuts_zero,sg]

end
end GLCAmitsurWordDG
