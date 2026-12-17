import GLCProjectorTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

abbrev sumFan : Cofan F := Cofan.mk _ (Sigma.ι F)
abbrev coc : Cocone (diagram F) := union (sumFan F)
abbrev inc (s : Finset J) : (diagram F).obj s ⟶ ∐ F := (coc F).ι.app s
abbrev cut (s : Finset J) : ∐ F ⟶ (diagram F).obj s :=
  retract _ (coproductIsCoproduct F) s

theorem inc_cut (s : Finset J) : inc F s ≫ cut F s = 𝟙 _ :=
  FieldStages.split _ (coproductIsCoproduct F) s

theorem inc_fix {s t : Finset J} (h : s ≤ t) :
    inc F s ≫ cut F t ≫ inc F t = inc F s := by
  have e : (diagram F).map (homOfLE h) ≫ inc F t = inc F s := (coc F).w _
  rw [← e,assoc,← assoc (inc F t),inc_cut,id_comp]

theorem exhaust_term (j : ℤ) (x : (∐ F).X j) :
    ∃ s : Finset J, ∀ t, s ≤ t → ((cut F t ≫ inc F t).f j).hom x = x := by
  letI := filtered J
  let E := eval (Mod k) (ComplexShape.up ℤ) j
  obtain ⟨s,y,e⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (Mod k)) (isColimitOfPreserves E
      (unionColimit (coproductIsCoproduct F)))) x
  change ((inc F s).f j).hom y = x at e
  refine ⟨s,fun t h => ?_⟩
  rw [← e]
  exact congrArg (fun m : (diagram F).obj s ⟶ ∐ F => (m.f j).hom y) (inc_fix F h)

theorem exhaust_linear (j : ℤ) {V : Mod k} [FiniteDimensional k V] (g : V ⟶ (∐ F).X j) :
    ∃ s : Finset J, ∀ t, s ≤ t → g ≫ (cut F t ≫ inc F t).f j = g := by
  let b := Module.finBasis k V
  choose c hc using fun i => exhaust_term F j (g.hom (b i))
  refine ⟨Finset.univ.sup c,fun t h => ?_⟩
  apply ModuleCat.hom_ext
  apply b.ext
  intro i
  exact hc i _ (le_trans (Finset.le_sup (f := c) (Finset.mem_univ i)) h)


/-- One finite stage fixes every component of a given cochain, without
any vanishing assumption on the differentials of the summands. -/
theorem cochain (a : BoundedFiniteFieldGrading A.X) {d : ℤ}
    (z : Cochain A (∐ F) d) :
    ∃ s, ((postcompose (R := k) (F := A) (cut F s ≫ inc F s)).f d).hom z = z := by
  obtain ⟨fin,l,r,off⟩ := a
  letI := fin
  choose c hc using fun i => exhaust_linear F (i+d) (z.v i (i+d) rfl)
  let s := (Finset.Icc l r).sup c
  refine ⟨s,?_⟩
  change z.comp (Cochain.ofHom _) (add_zero d) = z
  apply Cochain.ext
  intro i j hij
  have e : j = i+d := by omega
  subst j
  rw [Cochain.comp_zero_cochain_v,Cochain.ofHom_v]
  by_cases h : i ∈ Finset.Icc l r
  · exact hc i s (Finset.le_sup (f := c) h)
  rw [Finset.mem_Icc] at h
  exact (off i (by omega)).eq_of_src _ _

end GLCFoundations.FieldStages.Weights.FiniteSupport
