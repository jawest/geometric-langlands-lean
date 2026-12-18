import GLCSpectralStrictCycles

/-! # An elementwise criterion for the bundled quasi-isomorphism -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

open HomologicalComplex
variable {C : Data k V} {B : Data k W} (F : Morph C B)

def mapZ (z : Z C i) : Z B i := (cyclesMap (induced F) i).hom z

theorem read_map (z : Z C i) : readZ B (mapZ F z) = F.f (readZ C z) :=
  congrArg Subtype.val (congrArg (fun t => ModuleCat.Hom.hom t z) (cyclesMap_i (induced F) i))

theorem cls_map (z : Z C i) : (homologyMap (induced F) i).hom (cls C z) = cls B (mapZ F z) :=
  congrArg (fun t => ModuleCat.Hom.hom t z) (homologyπ_naturality (induced F) i)

theorem strict_qis
    (surj : ∀ j, ∀ y ∈ B.gr j, B.δ y = 0 →
      ∃ x ∈ C.gr j, C.δ x = 0 ∧ ∃ a ∈ B.gr (j-1), B.δ a + F.f x = y)
    (inj : ∀ j, ∀ x ∈ C.gr j, C.δ x = 0 →
      (∃ a ∈ B.gr (j-1), B.δ a = F.f x) → ∃ b ∈ C.gr (j-1), C.δ b = x) :
    QuasiIso (induced F) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let f := homologyMap (induced F) j
  have h : ∀ x, f.hom x = 0 → x = 0 := by
    intro x
    obtain ⟨z,rfl⟩ := cls_surjective C j x
    change (homologyMap (induced F) j).hom _ = 0 → _
    rw [cls_map, cls_zero, cls_zero, read_map]
    exact inj j _ (read_degree C z) (read_closed C z)
  haveI : Mono f := (ModuleCat.mono_iff_injective f).mpr fun x y e =>
    sub_eq_zero.mp (h (x-y) (by rw [map_sub]; exact sub_eq_zero.mpr e))
  haveI : Epi f := by
    apply (ModuleCat.epi_iff_surjective f).mpr
    intro y
    obtain ⟨w,rfl⟩ := cls_surjective B j y
    obtain ⟨x,hx,hc,a,ha,he⟩ := surj j _ (read_degree B w) (read_closed B w)
    obtain ⟨z,rfl⟩ := realize C hx hc
    refine ⟨cls C z, (cls_map F z).trans ((cls_eq B _ w).mpr ⟨a,ha,?_⟩)⟩
    rw [read_map]
    exact he
  exact isIso_of_mono_of_epi f

end
end GLCSpectral.Koszul
