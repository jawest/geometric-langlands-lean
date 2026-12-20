import GLCRightExactCycles
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open Spaces.Straight ConeTrack
open ApexSplit (R roundtrip)
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge criterion)
open CoherentNerve.Cocones
open SpaceBridge (plain forward)

variable (A)

theorem respects {f g : X ⟶ Y} (h : Homotopy f g) :
    Hom ((underlyingHom A).map f) ((underlyingHom A).map g) := by
  have r : reduced f = reduced g := by
    ext1 i
    rw [component,component,h.homologyMap_eq]
  letI := ApexSplit.kan A Y
  have t := roundtrip A f
  rw [r] at t
  exact t.trans (roundtrip A g).symm

theorem rightHom {f g : X ⟶ Y} (h : Homotopy f g) :
    Hom ((rights A).map f) ((rights A).map g) :=
  ((model_hom (respects A h)).post (rightIso k Y A).inv).pre (rightIso k X A).hom

theorem invert (f : X ⟶ Y) [QuasiIso f] : EquivMap ((underlyingHom A).map f) := by
  let e := fieldQuasiIsoHomotopyEquiv f
  refine ⟨(underlyingHom A).map e.inv,?_,?_⟩
  · rw [← Functor.map_comp,← (underlyingHom A).map_id]
    exact respects A e.homotopyHomInvId.symm
  rw [← Functor.map_comp,← (underlyingHom A).map_id]
  exact respects A e.homotopyInvHomId.symm

variable [IsFiltered J]

/-- Compare to any coherent cocone on the strict diagram, detected by
the ordinary cohomology cocones. The witness includes a single edge
of full cocones and homotopies on all actual right mapping legs. -/
theorem change (x : ConeData (nerveDiagram D) 0)
    (hx : ∀ d, Nonempty (IsColimit (Wide.result x d))) (a : PerfectNerve.Good A) :
    ∃ e : ConeData (nerveDiagram D) 1,
      (under _).δ 1 e = canonical D ∧ (under _).δ 0 e = x ∧
      ∃ f : FilteredField.point D ⟶ Wide.tip x, e.tip = edge f ∧ QuasiIso f ∧
      EquivMap (comparison A D ≫ (rights A).map f) ∧
      ∀ i, Hom ((rights A).map (Wide.inc x i))
        ((assembled A D).ι.app i ≫ comparison A D ≫ (rights A).map f) := by
  have h := (Wide.field_iff x).mpr hx
  have w := Windows.coherent_colimit D
  obtain ⟨e,s,t⟩ := Square.initial_edge w x
  obtain ⟨f,p⟩ := chain_of_edge (X:=FilteredField.point D) (Y:=Wide.tip x) e.tip
    ((congrArg ConeData.tip s).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip t).trans (simplicialNerveVertices.injective rfl))
  haveI q : QuasiIso f := by
    rw [criterion w s t,p,Square.apex_quasiIso k,arrow_edge] at h
    exact h
  refine ⟨e,s,t,f,p,q,?_,fun i => ?_⟩
  · let u : (plain A D).pt ⟶ SpaceBridge.total D A := forward A D
    obtain ⟨v,⟨H,l,r,_⟩,⟨L,m,n,_⟩⟩ := SpaceBridge.based D a
    have hu : EquivMap u := ⟨SimplicialModule.underlyingMap v,⟨H,l,r⟩,⟨L,m,n⟩⟩
    letI : SSet.KanComplex (plain A D).pt := (SpaceBridge.collected A D).pt.kan
    letI := ApexSplit.kan A (Wide.tip x)
    change (EquivMap ((Right.model.map u ≫ (rightIso k (FilteredField.point D) A).inv) ≫
      (rightIso k (FilteredField.point D) A).hom ≫ _ ≫ _))
    rw [assoc,Iso.inv_hom_id_assoc,← assoc,← Functor.map_comp]
    exact model_target _ (model_equiv (hu.comp (invert A f)))
  obtain ⟨u,b,r⟩ := Wide.readPost (vertex i) s t p
  have b' : Wide.inc x i = u :=
    edge_injective ((Wide.leg_exists x (vertex i)).choose_spec.symm.trans b)
  have z : Wide.inc (canonical D) i = FilteredField.leg D i :=
    edge_injective ((Wide.leg_exists (canonical D) (vertex i)).choose_spec.symm.trans (legs D i))
  rw [← assoc,leg_eq]
  have g : Homotopy (Wide.inc x i) (FilteredField.leg D i ≫ f) := by
    rw [b',← z]
    exact ((mappingGen_eq_iff k _ _).mp r).some
  have y := rightHom A g
  rw [Functor.map_comp] at y
  exact y

end GLCFoundations.RightExact
