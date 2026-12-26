import GLCAmitsurIntrinsicWord
import GLCAmitsurDGSpace

/-! The actual cochain-to-word map is strictly multiplicative.
A negative intermediate degree contributes zero since the middle
complex vanishes strictly there. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurEnriched
open GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom

open CochainComplex.HomComplex
open GLCAmitsurCup GLCAmitsurBarCycles GLCAmitsurRoof GLCAmitsurDG

variable {A : Type u} [CommRing A] {E F G : ZCh A}

theorem matrix_comp [F.IsStrictlyGE 0] {p q n : ℤ} (h : p+q = n)
    (f : Cochain E F p) (g : Cochain F G q) :
    (matrix (f.comp g h)).val = dot p (matrix f).val (matrix g).val := by
  funext i j
  by_cases d : (i:ℤ)+n = j
  · rw [entry _ i j d,dot]
    by_cases b : 0 ≤ (i:ℤ)+p
    · have e : (i:ℤ)+p = ((i:ℤ)+p).toNat := (Int.toNat_of_nonneg b).symm
      have t : (((i:ℤ)+p).toNat:ℤ)+q = j := by omega
      rw [Cochain.comp_v f g h i _ j e t,entry f _ _ e,entry g _ _ t]
    · rw [Cochain.comp_v f g h i ((i:ℤ)+p) j rfl (by omega),
        (F.isZero_of_isStrictlyGE 0 ((i:ℤ)+p) (by omega)).eq_of_tgt
          (f.v i ((i:ℤ)+p) rfl) 0,
        (matrix f).property i _ (by omega),Limits.zero_comp,Limits.zero_comp]
  · rw [(matrix (f.comp g h)).property i j d,
      dot_support p (matrix f).property (matrix g).property i j (by omega)]

theorem matrix_id (E : ZCh A) :
    (matrix (Cochain.ofHom (𝟙 E))).val = diagonal (𝟙 (portion E)) := by
  funext i j
  by_cases e : i = j
  · subst j
    rw [entry _ i i (add_zero _),Cochain.ofHom_v,diagonal_apply]
    rfl
  · rw [(matrix _).property i j (by omega),GLCAmitsurWordDG.diagonal_support _ i j (by omega)]

abbrev Objects (A : Type u) [CommRing A] := {E : ZCh A // E.IsStrictlyGE 0}
abbrev source (A : Type u) [CommRing A] :=
  (cochainDgModel (A := ModuleCat.{u} A) A).restrict (fun E : Objects A => E.val)

/-- No projection or unital functional is needed to embed the base. -/
def strictDG (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    DgModel.StrictFunctor (source A) (model A B) where
  obj E := E.val
  map E F := @forward A _ E.val F.val F.property B _ _
  map_id E := by
    apply Subtype.ext
    change liftV B (matrix (Cochain.ofHom (𝟙 E.val))).val = liftV B (diagonal _)
    rw [matrix_id]
  map_comp := by
    intro E F G p q n h f g
    letI := F.property
    change Cochain E.val F.val p at f
    change Cochain F.val G.val q at g
    apply Subtype.ext
    change liftV B (matrix (f.comp g h)).val =
      cup (GLCAmitsurWord.oddD q) p (liftV B (matrix g).val) (liftV B (matrix f).val)
    rw [matrix_comp h f g,GLCAmitsurCup.strict B (matrix g).property (matrix f).property]

end GLCAmitsurEnriched
