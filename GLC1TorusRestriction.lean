import GLC1TorusComparison

/-!
# Restricting matching torus covectors along a base arrow

A chart lift over g : Y ⟶ X specifies a chart above each chart of Y and a
commuting square. Restriction along those local arrows glues to restriction
along g. We need neither pullbacks in the site nor compatible choices of frames.
-/

set_option warningAsError true

open CategoryTheory Opposite

namespace GLC1.Torus.FramedCover

noncomputable section

universe u v w z

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{u}} {ι : Type u} {T : TorusAction O ι}
  {X Y Z : C}

/-- Over a base arrow, choose a factorization through a source chart
for each target chart. Both covers already carry torus frames. -/
structure ChartLift (D : FramedCover.{u,v} T X) (E : FramedCover.{u,w} T Y) (g : Y ⟶ X) where
  index : E.I → D.I
  arrow : ∀ j, E.U j ⟶ D.U (index j)
  comm : ∀ j, arrow j ≫ D.f (index j) = E.f j ≫ g

namespace ChartLift

variable {D : FramedCover.{u,v} T X} {E : FramedCover.{u,w} T Y}
  {F : FramedCover.{u,z} T Z} {g : Y ⟶ X} {h : Z ⟶ Y}
  (L : ChartLift D E g) (K : ChartLift E F h)

def identity (D : FramedCover.{u,v} T X) : ChartLift D D (𝟙 X) where
  index i := i
  arrow i := 𝟙 (D.U i)
  comm i := by simp

def comp : ChartLift D F (h ≫ g) where
  index k := L.index (K.index k)
  arrow k := K.arrow k ≫ L.arrow (K.index k)
  comm k := by rw [Category.assoc, L.comm, ← Category.assoc, K.comm, Category.assoc]

variable [Fintype ι] [DecidableEq ι]

/-- On each lifted chart, local restriction computes the chart of the
restricted global section. -/
theorem local_eq (A : D.matching) (j : E.I) :
    restrictCovector O (L.arrow j) (A.val (L.index j)) =
      (E.sectionEquiv ((coordinateSheaf O ι).val.map g.op (D.sectionEquiv.symm A))).val j := by
  obtain ⟨s, rfl⟩ := D.sectionEquiv.surjective A
  rw [D.sectionEquiv.symm_apply_apply, D.sectionEquiv_apply, coadjointFrame_restrict,
    E.sectionEquiv_apply]
  apply congrArg (coadjointFrame O ι (E.U j))
  let G := (coordinateSheaf O ι).val.presheaf ⋙ forget AddCommGrp
  change G.map (L.arrow j).op (G.map (D.f (L.index j)).op s) =
    G.map (E.f j).op (G.map g.op s)
  rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply,
    ← op_comp, ← op_comp, L.comm]

/-- Restrict the given covectors chart by chart. The new covectors
satisfy the coadjoint overlap equations in the target frames. -/
def family (A : D.matching) : E.matching :=
  ⟨fun j => restrictCovector O (L.arrow j) (A.val (L.index j)), by
    simp only [L.local_eq]
    exact (E.sectionEquiv ((coordinateSheaf O ι).val.map g.op (D.sectionEquiv.symm A))).property⟩

theorem family_eq (A : D.matching) :
    L.family A = E.sectionEquiv ((coordinateSheaf O ι).val.map g.op (D.sectionEquiv.symm A)) :=
  Subtype.ext (funext (L.local_eq A))

/-- The chartwise operation is semilinear for O(X) → O(Y). -/
def restrict : D.matching →ₛₗ[(O.val.map g.op).hom] E.matching where
  toFun := L.family
  map_add' A B := by rw [L.family_eq, L.family_eq, L.family_eq, map_add, map_add, map_add]
  map_smul' r A := by
    rw [L.family_eq, L.family_eq, map_smul]
    exact (congrArg E.sectionEquiv
      ((coordinateSheaf O ι).val.map_smul g.op r (D.sectionEquiv.symm A))).trans
        (map_smul E.sectionEquiv (O.val.map g.op r) _)

theorem restrict_apply (A : D.matching) (j : E.I) :
    (L.restrict A).val j = restrictCovector O (L.arrow j) (A.val (L.index j)) := rfl

/-- Gluing commutes with restriction along the base arrow. -/
theorem glue_restrict (A : D.matching) :
    E.sectionEquiv.symm (L.restrict A) =
      (coordinateSheaf O ι).val.map g.op (D.sectionEquiv.symm A) := by
  change E.sectionEquiv.symm (L.family A) = _
  rw [L.family_eq, E.sectionEquiv.symm_apply_apply]

/-- The semilinear map depends only on the base arrow and the two covers. -/
theorem restrict_independent (L' : ChartLift D E g) : L.restrict = L'.restrict := by
  apply LinearMap.ext
  intro A
  apply E.sectionEquiv.symm.injective
  rw [L.glue_restrict, L'.glue_restrict]

/-- Over the identity, recover the fixed-object comparison even for different covers. -/
theorem restrict_over_id {D' : FramedCover.{u,w} T X} (P : ChartLift D D' (𝟙 X))
    (A : D.matching) : P.restrict A = D.changeCover D' A := by
  apply D'.sectionEquiv.symm.injective
  rw [P.glue_restrict, D.glue_changeCover]
  let G := (coordinateSheaf O ι).val.presheaf ⋙ forget AddCommGrp
  exact FunctorToTypes.map_id_apply G (D.sectionEquiv.symm A)

theorem restrict_identity (A : D.matching) : (identity D).restrict A = A :=
  ((identity D).restrict_over_id A).trans (D.changeCover_self A)

/-- Contravariant composition of restrictions, with the composite chart lifts. -/
theorem restrict_comp (A : D.matching) :
    (L.comp K).restrict A = K.restrict (L.restrict A) := by
  apply F.sectionEquiv.symm.injective
  rw [(L.comp K).glue_restrict, K.glue_restrict, L.glue_restrict]
  let G := (coordinateSheaf O ι).val.presheaf ⋙ forget AddCommGrp
  exact FunctorToTypes.map_comp_apply G g.op h.op (D.sectionEquiv.symm A)

end ChartLift

end

end GLC1.Torus.FramedCover
