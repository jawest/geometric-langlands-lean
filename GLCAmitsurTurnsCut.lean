import GLCAmitsurTurnsPath

/-! Cutting the word total at a sufficient source bound. The loop comparison needs no flatness. The comparison starting on the integer dg Hom uses the bounded projective theorem. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurTurns
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}

open ComplexShape

theorem normalized_map (f : X ⟶ Y) :
    let e := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso
    N.map ((DK A).map f) ≫ (e.app (Y.truncLE' embeddingDownNat)).hom =
      (e.app (X.truncLE' embeddingDownNat)).hom ≫ truncLE'Map f embeddingDownNat :=
  (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso.hom.naturality
    (truncLE'Map f embeddingDownNat)

theorem send_face {P Q : SimplicialObject (ModuleCat.{u} A)} (f : P ⟶ Q)
    (t : P _⦋2⦌) (i : Fin 3) :
    D Q i (f.app (Opposite.op ⦋2⦌) t) = f.app (Opposite.op ⦋1⦌) (D P i t) :=
  ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op).symm t

variable (X Y : ZCh A) (B : Type u) [CommRing B] [Algebra A B]

abbrev before (k : ℤ) := simplicialWord (X⟦k⟧) (Y⟦k⟧) B
abbrev after (b k : ℤ) := simplicialWord ((tail X b)⟦k⟧) (Y⟦k⟧) B
abbrev cut (b k : ℤ) : before X Y B k ⟶ after X Y B b k :=
  (DK A).map (restrictWord X Y B b k)

theorem cut_iff (b k : ℤ) :
    Function.Bijective (piMap (cut X Y B b k)) ↔ QuasiIsoAt (restrictWord X Y B b k) (-1) :=
  path_iff _

variable (a b k : ℤ) [Y.IsStrictlyGE a] (h : b ≤ a)

include h in
theorem cut_bijective : Function.Bijective (piMap (cut X Y B b k)) :=
  (cut_iff X Y B b k).mpr (word_at X Y B a b k (-1) (by omega))

def cutIso (h : b ≤ a) : piOne (before X Y B k) ≃* piOne (after X Y B b k) :=
  MulEquiv.ofBijective _ (cut_bijective X Y B a b k h)

theorem cut_edge (h : b ≤ a) (x : basedEdges (before X Y B k)) :
    cutIso X Y B a b k h (turn _ x) =
      turn _ (mapBasedEdge _ (cut X Y B b k) x) :=
  piMap_turn _ x

include h in
theorem cut_triangle (x y z : basedEdges (before X Y B k)) :
    let e := mapBasedEdge _ (cut X Y B b k)
    fills _ (e x) (e y) (e z) ↔ fills _ x y z :=
  reflect _ (cut_bijective X Y B a b k h).1 x y z

include h in
theorem cut_represent (y : basedEdges (after X Y B b k)) :
    ∃ x : basedEdges (before X Y B k), ∃ t : (after X Y B b k) _⦋2⦌,
      D (after X Y B b k) 0 t = (mapBasedEdge _ (cut X Y B b k) x).val ∧
      D (after X Y B b k) 1 t = y.val ∧ D (after X Y B b k) 2 t = 0 :=
  represent _ (cut_bijective X Y B a b k h).2 y

variable [Module.FaithfullyFlat A B]

/-- The same loop comparison starting at the actual dg Hom of the
original integer complexes, using the signed translation and the cut. -/
def fromHom (m : ℤ) [X.IsStrictlyLE m] (p : ∀ i, Projective (X.X i))
    (hk : k ≤ a) (hb : b ≤ a) :
    piOne (dg X Y) ≃* piOne (after X Y B b k) :=
  pathsIso (GLCAmitsurRefine.toWords B X Y a b k hk) (by
    rw [GLCAmitsurRefine.toWords,← comparison_square]
    haveI := compare_at X Y B a m k (-1) p hk (by omega)
    haveI := word_at X Y B a b k (-1) (by simpa using hb)
    infer_instance)

theorem fromHom_edge (m : ℤ) [X.IsStrictlyLE m] (p : ∀ i, Projective (X.X i))
    (hk : k ≤ a) (hb : b ≤ a) (x : basedEdges (dg X Y)) :
    fromHom X Y B a b k m p hk hb (turn _ x) =
      turn _ (mapBasedEdge _ ((DK A).map (GLCAmitsurRefine.toWords B X Y a b k hk)) x) := by
  exact piMap_turn ((DK A).map (GLCAmitsurRefine.toWords B X Y a b k hk)) x

omit [Module.FaithfullyFlat A B] in
theorem factor (hk : k ≤ a) :
    (DK A).map (GLCAmitsurRefine.toWords B X Y a b k hk) =
      (DK A).map (GLCAmitsurWindow.compare X Y B a k hk) ≫ cut X Y B b k := by
  rw [GLCAmitsurRefine.toWords,← comparison_square]
  exact (DK A).map_comp _ _

end GLCAmitsurTurns
