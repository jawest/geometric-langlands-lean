import GLCProjectiveLineOverlap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Gluing the two affine charts of a projective-line model

Use the open D(X) with the inversion automorphism for the gluing.
The resulting coprojections form an open cover. Their scheme pullback
has the original overlap as its domain, and its projections act on
polynomials by inclusion and inversion respectively.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLC1.ProjectiveLine.TwoChart
noncomputable section
universe u

/-- The atlas has exactly two charts in the ambient scheme universe. -/
inductive Side : Type u
  | zero
  | infinity

open Side

private theorem noTriple (i j l : Side.{u}) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    False := by
  cases i <;> cases j <;> cases l <;> contradiction

variable {Y W : Scheme.{u}} (j : W ⟶ Y) [IsOpenImmersion j] (e : W ≅ W)

/-- Distinct charts meet along W. The reverse identification uses the inverse map. -/
private def offDiagonal : CategoryTheory.GlueData'.{u} Scheme.{u} where
  J := Side
  U _ := Y
  V _ _ _ := W
  f _ _ _ := j
  t i _ _ := match i with
    | zero => e.hom
    | infinity => e.inv
  t_inv i l h := by
    cases i <;> cases l <;> first | contradiction | exact e.hom_inv_id | exact e.inv_hom_id
  t' i l m h g p := (noTriple i l m h g p).elim
  t_fac i l m h g p := (noTriple i l m h g p).elim
  cocycle i l m h g p := (noTriple i l m h g p).elim

/-- Mathlib supplies the diagonal identities and all repeated-index cocycles. -/
def datum : Scheme.GlueData.{u} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (offDiagonal j e)
  f_open i l := by
    change IsOpenImmersion ((offDiagonal j e).f' i l)
    unfold GlueData'.f'
    split_ifs
    · infer_instance
    · exact IsOpenImmersion.comp _ j

/-- The overlap of the two coprojections is exactly the given open, with
the second projection twisted by e. -/
theorem overlap : IsPullback j (e.hom ≫ j) ((datum j e).ι zero) ((datum j e).ι infinity) := by
  let D := datum j e
  have h : IsPullback (D.f zero infinity) (D.t zero infinity ≫ D.f infinity zero)
      (D.ι zero) (D.ι infinity) :=
    IsPullback.of_isLimit (D.vPullbackConeIsLimit zero infinity)
  have h₀ : (zero : Side.{u}) ≠ infinity := by intro h; cases h
  have hV : D.V (zero, infinity) = W := by
    simp only [D, datum, GlueData.ofGlueData', offDiagonal, dif_neg h₀]
  refine h.of_iso (eqToIso hV) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [D, datum, GlueData.ofGlueData', GlueData'.f', offDiagonal, dif_neg h₀,
      Iso.refl_hom, Category.comp_id, eqToIso.hom]
  · simp only [D, datum, GlueData.ofGlueData', GlueData'.f', offDiagonal, dif_neg h₀,
      dif_neg h₀.symm, Iso.refl_hom, Category.comp_id, eqToIso.hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm


section Line
open Polynomial Overlap
variable (k : Type u) [Field k]
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "U₀" => punctured k

/-- Glue two copies of the affine line by the scheme inversion on D(X). -/
def atlas : Scheme.GlueData.{u} := datum (U₀).ι (inversion k)

def model : Scheme.{u} := (atlas k).glued

def chartMap (i : Side.{u}) : A₀ ⟶ model k := (atlas k).ι i

instance chartMap_open (i : Side.{u}) : IsOpenImmersion (chartMap k i) :=
  (atlas k).ι_isOpenImmersion i

def cover : (model k).OpenCover := (atlas k).openCover

theorem cover_map (i : Side.{u}) : (cover k).map i = chartMap k i := rfl

theorem chartMap_cover (x : model k) :
    ∃ (i : Side.{u}) (y : A₀), (chartMap k i).base y = x :=
  (atlas k).ι_jointly_surjective x

theorem isPullback : IsPullback (U₀).ι ((inversion k).hom ≫ (U₀).ι)
    (chartMap k zero) (chartMap k infinity) :=
  overlap (U₀).ι (inversion k)

theorem glue_condition :
    (U₀).ι ≫ chartMap k zero = (inversion k).hom ≫ (U₀).ι ≫ chartMap k infinity := by
  rw [← Category.assoc, (isPullback k).w]

/-- The actual scheme intersection of the chart images. -/
def overlapIso : (U₀).toScheme ≅ pullback (chartMap k zero) (chartMap k infinity) :=
  (isPullback k).isoPullback

theorem first : (overlapIso k).hom ≫ pullback.fst _ _ = (U₀).ι :=
  (isPullback k).isoPullback_hom_fst

theorem second : (overlapIso k).hom ≫ pullback.snd _ _ = (inversion k).hom ≫ (U₀).ι :=
  (isPullback k).isoPullback_hom_snd

private theorem restrict_top (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (Scheme.ΓSpecIso R).inv ≫ U.ι.appTop ≫ U.topIso.hom = StructureSheaf.toOpen R U := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

/-- Laurent coordinates of the polynomial pulled back along a map from D(X). -/
def coordinates (f : (U₀).toScheme ⟶ A₀) (p : k[X]) : LaurentPolynomial k :=
  scalars k (((Scheme.ΓSpecIso (.of k[X])).inv ≫ f.appTop ≫ (U₀).topIso.hom) p)

theorem first_polynomial (p : k[X]) :
    coordinates k ((overlapIso k).hom ≫ pullback.fst _ _) p = p.toLaurent := by
  rw [first, coordinates, restrict_top]
  exact scalars_toOpen k p

theorem second_polynomial (p : k[X]) :
    coordinates k ((overlapIso k).hom ≫ pullback.snd _ _) p =
      LaurentPolynomial.invert p.toLaurent := by
  rw [second, coordinates, Scheme.comp_appTop, ← scalars_toOpen k p, ← scalars_pull]
  have h : (Scheme.ΓSpecIso (.of k[X])).inv ≫
        ((U₀).ι.appTop ≫ (inversion k).hom.appTop) ≫ (U₀).topIso.hom =
      StructureSheaf.toOpen (CommRingCat.of k[X]) U₀ ≫ pull k := by
    rw [← restrict_top, pull]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h]
  rfl

end Line

end
end GLC1.ProjectiveLine.TwoChart
