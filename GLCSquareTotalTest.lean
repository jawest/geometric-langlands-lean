import GLCSquareTotalApex
import GLCSquarePre

/-! # Two independent rational tracks with the same five edges -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex Simplicial SimplicialCategory
open scoped ZeroObject
set_option warningAsError true
noncomputable section
namespace GLCFoundations.SquareTotal.Rational
open CoherentNerve ConeRotation Square.Rational
open FiberCone.Cospan (line z)
local instance : SimplicialCategory (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  mappingSimplicialCategory ℚ
local notation "g" => (0 : line ⟶ (0 : CochainComplex (ModuleCat ℚ) ℤ))
local notation "i" => mappingCone.inr z
local notation "j" => (0 : (0 : CochainComplex (ModuleCat ℚ) ℤ) ⟶ C)
variable (t u : ℚ)

def two : Cell z g i j where
  d := 0
  l := path t
  r := path u
  ls := path_start t
  rs := path_start u
  lt := path_end t
  rt := by rw [zero_comp]; simpa only [z,zero_comp] using path_end u

theorem common : N.δ 1 (two t u).lo = N.δ 1 (two t u).hi :=
  (withPath_faces z i (two t u).l (two t u).lt _ (two t u).ls).2.2.trans
    (withPath_faces g j (two t u).r (two t u).rt _ (two t u).rs).2.2.symm

def square : Square.Diagram N := ConeTrack.glue _ _ (common t u)

theorem faces : Square.lo (square t u) = (two t u).lo ∧ Square.hi (square t u) = (two t u).hi :=
  ConeTrack.glue_triangles _ _ (common t u)

theorem fixed :
    Square.Starts (square t u) (edge z) (edge g) ∧ Square.Ends (square t u) (edge i) (edge j) ∧
      N.δ 1 (Square.lo (square t u)) = edge (0 : line ⟶ C) := by
  have a := withPath_faces z i (two t u).l (two t u).lt _ (two t u).ls
  have b := withPath_faces g j (two t u).r (two t u).rt _ (two t u).rs
  unfold Square.Starts Square.Ends
  rw [(faces t u).1,(faces t u).2]
  exact ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,a.2.2⟩

theorem track_eq : (two t u).track = (t-u) • mappingCone.inl z := by
  change (simplexRead ℚ line C 1).hom (path t) - (simplexRead ℚ line C 1).hom (path u) = _
  rw [path_read,path_read,sub_smul]

def value : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  (e.inv ≫ (two t u).track.v 0 (-1) (by decide) ≫
    (mappingCone.fst z).1.v (-1) 0 (by decide) ≫ e.hom).hom (1 : ℚ)

theorem value_eq : value t u = t-u := by
  unfold value
  dsimp only
  rw [track_eq,Cochain.smul_v,Linear.smul_comp,mappingCone.inl_v_fst_v_assoc,
    Linear.comp_smul,Iso.inv_hom_id]
  change (t-u) * 1 = t-u
  exact mul_one _

theorem zero_path : path 0 = constant (g ≫ j) := by
  apply ConeTrack.edge_ext ℚ C
  · change (sHom line C).δ 1 (path 0) = (sHom line C).δ 1 (constant (g ≫ j))
    rw [path_start,constant_face,zero_comp]
  rw [path_read,zero_smul,← constant_degen]
  exact (simplexRead_degenerate ℚ line C (n := 0) 0 _).symm

theorem old_faces : Square.lo (family t) = (two t 0).lo ∧
    Square.hi (family t) = (two t 0).hi := by
  refine ⟨(triangles t).1,(triangles t).2.trans ?_⟩
  refine (strict_triangle g j).symm.trans ?_
  have aux {x y : (sHom line C) _⦋1⦌}
      (a : (sHom line C).δ 0 x = homEquiv' _ _ (g ≫ j))
      (b : (sHom line C).δ 0 y = homEquiv' _ _ (g ≫ j)) (h : x = y) :
      withPath g j x a = withPath g j y b := by subst y; rfl
  exact aux _ (two t 0).rt zero_path.symm

theorem out_eq : (two t u).out = (two (t-u) 0).out := by
  have aux {x y : Cell z g i j} (h : x.track = y.track) : x.out = y.out := by
    apply Cochain.ofHom_injective
    rw [Cell.out,Cell.out,outMap,outMap,mappingCone.ofHom_desc,mappingCone.ofHom_desc,h]
  apply aux
  rw [track_eq,track_eq,sub_zero]

theorem both : (Square.IsPushout (square t u) ↔ t ≠ u) ∧
    (Square.IsPullback (square t u) ↔ t ≠ u) := by
  have w := (two t u).post_test _ (faces t u).1 (faces t u).2
  rw [out_eq,← (two (t-u) 0).post_test _ (old_faces _).1 (old_faces _).2,
    family_pushout,sub_ne_zero] at w
  exact ⟨w,(pushout_iff_pullback (square t u)).symm.trans w⟩

theorem sign_test :
    value 1 2 = -1 ∧ value 1 1 = 0 ∧
    Square.IsPushout (square 1 2) ∧ Square.IsPullback (square 1 2) ∧
    ¬ Square.IsPushout (square 1 1) ∧ ¬ Square.IsPullback (square 1 1) := by
  rw [value_eq,value_eq,(both 1 2).1,(both 1 2).2,(both 1 1).1,(both 1 1).2]
  norm_num

end GLCFoundations.SquareTotal.Rational
