import GLCProjectiveDeformGauge

/-! The ordinary change-of-frame problem and its obstruction on the overlap. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

/-- Exactly the constant changes of frame act trivially. -/
theorem stabilizer (g : Pairs k) :
    gauge k g = 0 ↔ ∃ a : k, diagonal k a = g := by
  constructor
  · intro h
    have hg : dZero k g = 0 := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    obtain ⟨a,ha⟩ := (degreeZero k).surjective ⟨g,LinearMap.mem_ker.mpr hg⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  · rintro ⟨a,rfl⟩
    exact constant_gauge k a

/-- Horizontal variations are precisely infinitesimal changes of frame. -/
theorem gauge_exact (s : Variations k) :
    defect k s = 0 ↔ ∃ g : Pairs k, gauge k g = s := by
  constructor
  · intro h
    have e := exact_middle k
    rw [ShortComplex.moduleCat_exact_iff] at e
    obtain ⟨g,hg⟩ := e (s.2,s.1) h
    exact ⟨g,Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩
  · rintro ⟨g,rfl⟩
    exact defect_gauge k g

/-- The remaining overlap equations have precisely one obstruction. -/
theorem obstruction (w : Intersection k) :
    (∃ s : Variations k, defect k s = w) ↔ residue k w = 0 := by
  rw [← LinearMap.mem_ker, ← range_residue]
  exact ⟨fun ⟨s,h⟩ => ⟨(s.2,s.1),h⟩,fun ⟨s,h⟩ => ⟨(s.2,s.1),h⟩⟩

theorem dlog_not_boundary (s : Variations k) : defect k s ≠ dlog k := by
  intro h
  have e := (obstruction k _).mp ⟨s,h⟩
  rw [residue_dlog] at e
  exact one_ne_zero e

end
end GLC1.ProjectiveLine.Linearized
