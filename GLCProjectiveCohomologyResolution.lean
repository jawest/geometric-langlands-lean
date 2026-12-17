import GLCProjectiveCohomologySections
import GLCProjectiveLineResolution

/-! The underlying abelian sheaves retain the kernel and the actual local epimorphism of the twist resolution. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 165000

open AlgebraicGeometry TwoChart Equalizer Resolution
variable {Y : Scheme.{u}}

abbrev underlying (M : Y.Modules) : Ab Y.carrier :=
  (SheafOfModules.toSheaf Y.ringCatSheaf).obj M

variable (k : Type u) [Field k] (z : ℤ)
local notation "L" => model k
local notation "F" => SheafOfModules.toSheaf (Scheme.ringCatSheaf (model k))

def sequence : ShortComplex (Ab (L).carrier) := (resolution k z).map F

theorem short_exact : (sequence k z).ShortExact := by
  have h := shortExact k z
  haveI := h.mono_f
  refine ShortComplex.ShortExact.mk' (h.exact.map_of_mono_of_preservesKernel F h.mono_f
    (by infer_instance)) ?_ ?_
  · exact preserves_mono_of_preservesLimit F (resolution k z).f
  · letI : Sheaf.IsLocallySurjective ((F).map (differential k z)) :=
      locally_surjective k z
    exact Sheaf.epi_of_isLocallySurjective ((F).map (differential k z))

private theorem top_pair {P Q : Y.Modules} (a : P.val.obj (op ⊤)) (b : Q.val.obj (op ⊤)) :
    ∃ s : (P ⨯ Q).val.obj (op ⊤), (prod.fst : P ⨯ Q ⟶ P).val.app (op ⊤) s = a ∧
      (prod.snd : P ⨯ Q ⟶ Q).val.app (op ⊤) s = b := by
  let l : P ⟶ P ⨯ Q := prod.lift (𝟙 P) 0
  let r : Q ⟶ P ⨯ Q := prod.lift 0 (𝟙 Q)
  refine ⟨l.val.app (op ⊤) a + r.val.app (op ⊤) b, ?_, ?_⟩
  · rw [map_add]
    change (l ≫ prod.fst).val.app (op ⊤) a + (r ≫ prod.fst).val.app (op ⊤) b = a
    rw [show l ≫ prod.fst = 𝟙 P from prod.lift_fst _ _, show r ≫ prod.fst = 0 from
      prod.lift_fst _ _]
    exact add_zero a
  · rw [map_add]
    change (l ≫ prod.snd).val.app (op ⊤) a + (r ≫ prod.snd).val.app (op ⊤) b = b
    rw [show l ≫ prod.snd = 0 from prod.lift_snd _ _, show r ≫ prod.snd = 𝟙 Q from
      prod.lift_snd _ _]
    exact zero_add b

open scoped Cech
theorem top_range (x : Cech.Intersection k) :
    (∃ y : Global (sequence k z).X₂, (sequence k z).g.val.app (op ⊤) y = x) ↔
      x ∈ LinearMap.range (Cech.sectionDifference k z) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, (differential_top k z y).symm.trans hy⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    obtain ⟨s, ha, hb⟩ := top_pair (P := chartPush k Side.zero) (Q := chartPush k Side.infinity) a b
    exact ⟨s, (differential_top k z s).trans (by rw [ha, hb])⟩

end
end GLC1.ProjectiveLine.Cohomology
