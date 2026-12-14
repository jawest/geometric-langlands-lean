import GLCAffineTildeQuotientOverlap

/-! Glue the affine fractional images into a restriction-compatible assignment on sections. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientOverlap
namespace GLCAffineTildeQuotientGluing
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
variable {G : (Spec (CommRingCat.of R)).Modules} (a : M ⟶ Global G)
local notation "O" => Opens (PrimeSpectrum.Top R)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000

/-- A presentation of the restriction of an actual tilde section to a chart. -/
structure Chart {U : O} (s : M.tildeInModuleCat.obj (op U)) where
  V : O
  i : V ⟶ U
  m : M
  d : R
  unit_on : V ≤ PrimeSpectrum.basicOpen d
  eq_fraction : Tilde.const M m d V (fun _ h => unit_on h) = M.tildeInModuleCat.map i.op s

theorem chart_cover {U : O} (s : M.tildeInModuleCat.obj (op U)) :
    U ≤ iSup (fun q : Chart (M := M) s => q.V) := by
  intro p hp
  obtain ⟨V, hV, i, m, d, hd, hs⟩ := Tilde.exists_const M U s p hp
  exact Opens.mem_iSup.mpr ⟨⟨V, i, m, d, fun p hp => hd p hp, hs⟩, hV⟩

/-- Restrict the chart to a smaller open without changing its fraction. -/
def Chart.shrink {U W : O} {s : M.tildeInModuleCat.obj (op U)} (q : Chart (M := M) s) (j : W ⟶ q.V) :
    Chart (M := M) s where
  V := W
  i := j ≫ q.i
  m := q.m
  d := q.d
  unit_on := j.le.trans q.unit_on
  eq_fraction := by
    rw [op_comp, M.tildeInModuleCat.map_comp, ModuleCat.comp_apply, ← q.eq_fraction]
    rfl

/-- Regard a chart of a restricted section as a chart of the original section. -/
def Chart.lift {U V : O} {s : M.tildeInModuleCat.obj (op U)} (i : V ⟶ U)
    (q : Chart (M := M) (M.tildeInModuleCat.map i.op s)) : Chart (M := M) s where
  V := q.V
  i := q.i ≫ i
  m := q.m
  d := q.d
  unit_on := q.unit_on
  eq_fraction := by
    rw [op_comp, M.tildeInModuleCat.map_comp, ModuleCat.comp_apply]
    exact q.eq_fraction

private abbrev additiveSheaf (G : (Spec (CommRingCat.of R)).Modules) :=
  (SheafOfModules.toSheaf _).obj G

private theorem chart_compatible {U : O} (s : M.tildeInModuleCat.obj (op U)) :
    TopCat.Presheaf.IsCompatible (additiveSheaf G).val
      (fun q : Chart (M := M) s => q.V) (fun q => quotient (G := G) a q.V q.m q.d q.unit_on) := by
  intro q r
  change G.val.map (Opens.infLELeft q.V r.V).op (quotient (G := G) a q.V q.m q.d q.unit_on) =
    G.val.map (Opens.infLERight q.V r.V).op (quotient (G := G) a r.V r.m r.d r.unit_on)
  rw [quotient_res, quotient_res]
  apply quotient_eq_of_const
  let q' := q.shrink (Opens.infLELeft q.V r.V)
  let r' := r.shrink (Opens.infLERight q.V r.V)
  exact q'.eq_fraction.trans ((congrArg (fun j => M.tildeInModuleCat.map j.op s)
    (Subsingleton.elim q'.i r'.i)).trans r'.eq_fraction.symm)

/-- There is a unique section with the prescribed local quotient on every chart. -/
theorem existsUnique_onCharts {U : O} (s : M.tildeInModuleCat.obj (op U)) :
    ∃! y : G.val.obj (op U), ∀ q : Chart (M := M) s,
      G.val.map q.i.op y = quotient (G := G) a q.V q.m q.d q.unit_on :=
  TopCat.Sheaf.existsUnique_gluing' (additiveSheaf G) (fun q : Chart (M := M) s => q.V) U
    (fun q => q.i) (chart_cover s) _ (chart_compatible (G := G) a s)

/-- The section obtained by gluing the images of all its local fractions. -/
def onSections {U : O} (s : M.tildeInModuleCat.obj (op U)) : G.val.obj (op U) :=
  (existsUnique_onCharts (G := G) a s).exists.choose

theorem onSections_chart {U : O} {s : M.tildeInModuleCat.obj (op U)} (q : Chart (M := M) s) :
    G.val.map q.i.op (onSections (G := G) a s) = quotient (G := G) a q.V q.m q.d q.unit_on :=
  (existsUnique_onCharts (G := G) a s).exists.choose_spec q

/-- The gluing of a section that is itself a single fraction is its local quotient. -/
theorem onSections_const (U : O) (m : M) (d : R) (hd : U ≤ PrimeSpectrum.basicOpen d) :
    onSections (G := G) a (Tilde.const M m d U (fun _ h => hd h)) =
      quotient (G := G) a U m d hd := by
  let q : Chart (M := M) (Tilde.const M m d U (fun _ h => hd h)) :=
    ⟨U, 𝟙 U, m, d, hd, by rw [op_id, M.tildeInModuleCat.map_id, ModuleCat.id_apply]⟩
  have h := onSections_chart (G := G) a q
  change (additiveSheaf G).val.map ((𝟙 U).op) (onSections (G := G) a
    (Tilde.const M m d U (fun _ h => hd h))) = _ at h
  rw [op_id, (additiveSheaf G).val.map_id, ConcreteCategory.id_apply] at h
  exact h

/-- Gluing commutes with actual sheaf restriction. -/
theorem onSections_res {U V : O} (i : V ⟶ U) (s : M.tildeInModuleCat.obj (op U)) :
    G.val.map i.op (onSections (G := G) a s) =
      onSections (G := G) a (M.tildeInModuleCat.map i.op s) := by
  let t := M.tildeInModuleCat.map i.op s
  refine TopCat.Sheaf.eq_of_locally_eq' (additiveSheaf G) (fun q : Chart (M := M) t => q.V) V
    (fun q => q.i) (chart_cover t) _ _ (fun q => ?_)
  change (additiveSheaf G).val.map q.i.op
    ((additiveSheaf G).val.map i.op (onSections (G := G) a s)) =
      G.val.map q.i.op (onSections (G := G) a t)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  exact (onSections_chart (G := G) a (q.lift i)).trans
    (onSections_chart (G := G) a q).symm

end
end GLCAffineTildeQuotientGluing
