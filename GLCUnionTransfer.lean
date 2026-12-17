import GLCUnionLift
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (T : Tower K) (d : K ⟶ S)
namespace Steps
open Shell (source)
variable {T d} (F : Steps T d)
open FieldStages.Weights.Telescope (spine generator meeting assemble_gen spine_ext
  both_left both_right back_one)

open FieldStages.Weights.Telescope (naturals inclusion)
open FieldStages.Weights.Telescope.Ordinal (initial_iff covers)
variable [SSet.Quasicategory S]

theorem transfer (z w : F.bridge _⦋0⦌) :
    Reflection.contracts (Right.space (F.toSpine.app _ z) (F.toSpine.app _ w)) ↔
      Reflection.contracts (Right.space (F.toUnion.app _ z) (F.toUnion.app _ w)) := by
  have a := F.spine_covers.right z w
  have b := F.union_covers.right z w
  exact ⟨fun e => b.down (a.up e),fun e => a.down (b.up e)⟩

theorem initial_iff_spine (z : F.bridge _⦋0⦌) :
    IsColimitVertex F.seq (F.toSpine.app _ z) ↔ IsColimitVertex d (F.toUnion.app _ z) := by
  constructor
  · intro h
    refine ⟨under_quasi _,fun v => ?_⟩
    obtain ⟨w,rfl⟩ := F.union_covers.point v
    exact (F.transfer z w).mp (h.2 _)
  intro h
  refine ⟨under_quasi _,fun v => ?_⟩
  obtain ⟨w,rfl⟩ := F.spine_covers.point v
  exact (F.transfer z w).mpr (h.2 _)

variable {c : naturals ⟶ S} (h : inclusion ≫ c = F.seq)

/-- Any coherent extension of the chosen apex edges works. We keep
the actual restriction of its colimit cocone, including every track. -/
theorem from_ordinal (v : ConeData c 0) (hv : IsColimitVertex c v) (h : inclusion ≫ c = F.seq) :
    ∃ z : Witness F 0, assemble z = (restrict inclusion h).app _ v ∧
      IsColimitVertex d (F.toUnion.app (op ⦋0⦌) z) ∧
      (F.toUnion.app (op ⦋0⦌) z).tip = v.tip := by
  obtain ⟨z,e⟩ := F.spine_covers.point ((restrict inclusion h).app _ v)
  refine ⟨z,e,(F.initial_iff_spine z).mp ?_,congrArg ConeData.tip e⟩
  rw [e]
  exact (initial_iff h v).mp hv

include h in
theorem ordinal_iff (a : S _⦋0⦌) :
    (∃ v, IsColimitVertex c v ∧ v.tip = a) ↔ ∃ v, IsColimitVertex d v ∧ v.tip = a := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨z,_,u,e⟩ := F.from_ordinal v hv h
    exact ⟨_,u,e⟩
  rintro ⟨v,hv,rfl⟩
  obtain ⟨z,rfl⟩ := F.union_covers.point v
  obtain ⟨q,e⟩ := (covers h).point (F.toSpine.app _ z)
  refine ⟨q,(initial_iff h q).mpr ?_,congrArg ConeData.tip e⟩
  rw [e]
  exact (F.initial_iff_spine z).mpr hv

end Steps
end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
