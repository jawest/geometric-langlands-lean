import Mathlib.AlgebraicTopology.DoldKan.Decomposition
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.CategoryTheory.Idempotents.HomologicalComplex
import Mathlib.Algebra.Homology.QuasiIso

/-! # Cosimplicial normalization as a natural direct summand

Dualize Mathlib's finite Dold–Kan projector. The splitting is taken
in the category of cochain complexes, so it respects the alternating
coface differential as well as any internal differential.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u

open DoldKan CategoryTheory.Preadditive
variable {C : Type*} [Category C] [Preadditive C]

abbrev dual (X : CosimplicialObject C) :=
  (cosimplicialSimplicialEquiv C).functor.obj (op X)

def projector (X : CosimplicialObject C) (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := dual X)).f n).unop

theorem projector_idem (X : CosimplicialObject C) (n : ℕ) :
    projector X n ≫ projector X n = projector X n := by
  rw [projector, ← unop_comp, PInfty_f_idem]

theorem projector_natural {X Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    f.app ⦋n⦌ ≫ projector Y n = projector X n ≫ f.app ⦋n⦌ := by
  have h := PInfty_f_naturality n ((cosimplicialSimplicialEquiv C).functor.map f.op)
  have e := congrArg Quiver.Hom.unop h
  rw [unop_comp, unop_comp] at e
  exact e.symm

theorem projector_d (X : CosimplicialObject C) (n : ℕ) :
    projector X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ projector X (n+1) := by
  rw [AlternatingCofaceMapComplex.d_eq_unop_d, projector, projector, ← unop_comp, ← unop_comp]
  have h := (PInfty (X := dual X)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at h
  exact congrArg Quiver.Hom.unop h.symm

theorem fixed_iff {X : CosimplicialObject C} {n : ℕ} {Z : C} (a : Z ⟶ X.obj ⦋n+1⦌) :
    a ≫ projector X (n+1) = a ↔ ∀ i : Fin (n+1), a ≫ X.σ i = 0 := by
  constructor
  · intro h i
    have e := congrArg Quiver.Hom.unop (σ_comp_PInfty (dual X) i)
    rw [unop_comp, unop_zero] at e
    rw [← h, assoc, show projector X (n+1) ≫ X.σ i = 0 from e, comp_zero]
  intro h
  have z (i : Fin (n+1)) : (dual X).σ i ≫ a.op = 0 := by
    have e := congrArg Quiver.Hom.op (h i)
    rw [op_comp, op_zero] at e
    exact e
  have e : (Q (n+1) (X := dual X)).f (n+1) ≫ a.op = 0 := by
    rw [decomposition_Q, sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [assoc, assoc, z, comp_zero, comp_zero]
  have u : (P (n+1) (X := dual X)).f (n+1) ≫ a.op = a.op := by
    rw [← add_zero ((P (n+1) (X := dual X)).f (n+1) ≫ a.op), ← e, ← add_comp,
      P_add_Q_f]
    exact CategoryTheory.Category.id_comp a.op
  have v := congrArg Quiver.Hom.unop u
  rw [unop_comp] at v
  exact v

abbrev full (X : CosimplicialObject C) := (alternatingCofaceMapComplex C).obj X
abbrev fullMap {X Y : CosimplicialObject C} (f : X ⟶ Y) :=
  (alternatingCofaceMapComplex C).map f

def project (X : CosimplicialObject C) : full X ⟶ full X :=
  CochainComplex.ofHom _ _ (AlternatingCofaceMapComplex.d_squared X) _ _ (AlternatingCofaceMapComplex.d_squared X) (projector X) (projector_d X)

theorem project_idem (X : CosimplicialObject C) : project X ≫ project X = project X :=
  HomologicalComplex.hom_ext _ _ (projector_idem X)

theorem project_natural {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    fullMap f ≫ project Y = project X ≫ fullMap f :=
  HomologicalComplex.hom_ext _ _ (projector_natural f)

variable [IsIdempotentComplete C]

structure Splitting (X : CosimplicialObject C) where
  obj : CochainComplex C ℕ
  i : obj ⟶ full X
  r : full X ⟶ obj
  ir : i ≫ r = 𝟙 obj
  ri : r ≫ i = project X

def split (X : CosimplicialObject C) : Splitting X := Classical.choice (by
  obtain ⟨Y,i,r,h,e⟩ := IsIdempotentComplete.idempotents_split _ _ (project_idem X)
  exact ⟨⟨Y,i,r,h,e⟩⟩)

abbrev normalized (X : CosimplicialObject C) := (split X).obj

def normalizedMap {X Y : CosimplicialObject C} (f : X ⟶ Y) : normalized X ⟶ normalized Y :=
  (split X).i ≫ fullMap f ≫ (split Y).r

theorem normalized_i {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    normalizedMap f ≫ (split Y).i = (split X).i ≫ fullMap f := by
  rw [normalizedMap, assoc, assoc, (split Y).ri, project_natural, ← (split X).ri,
    ← assoc, ← assoc, (split X).ir, id_comp]

theorem normalized_r {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    (split X).r ≫ normalizedMap f = fullMap f ≫ (split Y).r := by
  rw [normalizedMap, ← assoc, (split X).ri, ← assoc, ← project_natural,
    ← (split Y).ri, assoc, assoc, (split Y).ir, comp_id]

def normalizer (C : Type*) [Category C] [Preadditive C] [IsIdempotentComplete C] :
    CosimplicialObject C ⥤ CochainComplex C ℕ where
  obj := normalized
  map f := normalizedMap f
  map_id X := by rw [normalizedMap, fullMap, CategoryTheory.Functor.map_id, id_comp, (split X).ir]
  map_comp f g := by
    rw [normalizedMap, fullMap, CategoryTheory.Functor.map_comp, assoc]
    change _ = normalizedMap f ≫ (split _).i ≫ fullMap g ≫ (split _).r
    rw [← assoc (normalizedMap f), normalized_i, assoc]

def normalizationRetract {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    RetractArrow (normalizedMap f) (fullMap f) where
  i := Arrow.homMk (split X).i (split Y).i (normalized_i f).symm
  r := Arrow.homMk (split X).r (split Y).r (normalized_r f)
  retract := Arrow.hom_ext _ _ (split X).ir (split Y).ir

theorem fixed_factor {X : CosimplicialObject C} {n : ℕ} {Z : C} (a : Z ⟶ X.obj ⦋n+1⦌) :
    (∃ b : Z ⟶ (normalized X).X (n+1), b ≫ (split X).i.f (n+1) = a) ↔
      ∀ i : Fin (n+1), a ≫ X.σ i = 0 := by
  rw [← fixed_iff]
  change _ ↔ a ≫ (project X).f (n+1) = a
  rw [← (split X).ri, HomologicalComplex.comp_f]
  constructor
  · rintro ⟨b, rfl⟩
    have e := congrArg (fun t => HomologicalComplex.Hom.f t (n+1)) (split X).ir
    dsimp only at e
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at e
    rw [assoc, ← assoc ((split X).i.f _), e, id_comp]
  · exact fun h => ⟨a ≫ (split X).r.f _, by rw [assoc, h]⟩

end
end GLCTorusTotal
