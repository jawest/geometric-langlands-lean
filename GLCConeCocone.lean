import GLCConeTriangle

/-! # The cone cocone in the homotopy coherent nerve

The two triangles share the zero diagonal. Gluing them gives an actual
simplicial square, with a zero object at its remaining corner.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
open scoped ZeroObject
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConeTrack
open CoherentNerve

section Glue
variable {S : SSet.{u}} (a b : S _⦋2⦌) (hd : S.δ 1 a = S.δ 1 b)

def glue : Δ[1] ⊗ Δ[1] ⟶ S where
  app _ z := KanSquare.run a b z.1.down z.2.down
  naturality _ _ f := by
    funext z
    exact KanSquare.run_naturality a b hd z.1.down z.2.down f.unop

def lower : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))

def upper : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1))

theorem glue_triangles :
    (glue a b hd).app (op ⦋2⦌) lower = a ∧ (glue a b hd).app (op ⦋2⦌) upper = b :=
  KanSquare.run_triangles a b hd

end Glue

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {F G : CochainComplex A ℤ}
  (f : F ⟶ G) [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]

/-- The other coherent triangle factors through the chosen zero object. -/
def zeroTriangle : (mappingNerve (A := A) k) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  exact triangle (0 : F ⟶ (0 : CochainComplex A ℤ)) (0 : (0 : CochainComplex A ℤ) ⟶ mappingCone f)

theorem zeroTriangle_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (zeroTriangle k f) = edge (0 : F ⟶ (0 : CochainComplex A ℤ)) ∧
    (mappingNerve k).δ 0 (zeroTriangle k f) = edge (0 : (0 : CochainComplex A ℤ) ⟶ mappingCone f) ∧
    (mappingNerve k).δ 1 (zeroTriangle k f) = edge (0 : F ⟶ mappingCone f) := by
  letI := mappingSimplicialCategory (A := A) k
  have h := triangle_faces (0 : F ⟶ (0 : CochainComplex A ℤ))
    (0 : (0 : CochainComplex A ℤ) ⟶ mappingCone f)
  rw [zero_comp] at h
  exact h

theorem diagonal : (mappingNerve k).δ 1 (coneTriangle k f) =
    (mappingNerve k).δ 1 (zeroTriangle k f) :=
  (coneTriangle_faces k f).2.2.trans (zeroTriangle_faces k f).2.2.symm

/-- The simplicial square F → G, F → 0, G → Cone(f), 0 → Cone(f). -/
def cocone : Δ[1] ⊗ Δ[1] ⟶ mappingNerve (A := A) k :=
  glue _ _ (diagonal k f)

theorem cocone_triangles :
    (cocone k f).app (op ⦋2⦌) lower = coneTriangle k f ∧
    (cocone k f).app (op ⦋2⦌) upper = zeroTriangle k f :=
  glue_triangles _ _ (diagonal k f)

/-- All outer edges, as actual restrictions of the square. -/
theorem cocone_edges :
    letI := mappingSimplicialCategory (A := A) k
    let Q := (Δ[1] ⊗ Δ[1] : SSet.{max v u})
    (cocone k f).app (op ⦋1⦌) (Q.δ 2 lower) = edge f ∧
    (cocone k f).app (op ⦋1⦌) (Q.δ 0 lower) = edge (mappingCone.inr f) ∧
    (cocone k f).app (op ⦋1⦌) (Q.δ 2 upper) = edge (0 : F ⟶ (0 : CochainComplex A ℤ)) ∧
    (cocone k f).app (op ⦋1⦌) (Q.δ 0 upper) = edge (0 : (0 : CochainComplex A ℤ) ⟶ mappingCone f) := by
  letI := mappingSimplicialCategory (A := A) k
  let Q := (Δ[1] ⊗ Δ[1] : SSet.{max v u})
  have h (i : Fin 3) (z : Q _⦋2⦌) :
      (cocone k f).app (op ⦋1⦌) (Q.δ i z) =
        (mappingNerve k).δ i ((cocone k f).app (op ⦋2⦌) z) :=
    congrFun ((cocone k f).naturality (SimplexCategory.δ i).op) z
  dsimp only
  rw [h, h, h, h, (cocone_triangles k f).1, (cocone_triangles k f).2]
  exact ⟨(coneTriangle_faces k f).1, (coneTriangle_faces k f).2.1,
    (zeroTriangle_faces k f).1, (zeroTriangle_faces k f).2.1⟩

end GLCFoundations.ConeTrack
