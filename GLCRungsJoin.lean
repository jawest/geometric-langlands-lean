import GLCRungsFinal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

open FieldStages.Weights.Telescope.Idem.Transfer (single single_front single_back single_pull)

/-- Undo the convention for the dimension of the mixed block. -/
def unpack (n : ℕ) : ⦋n+1⦌ ⟶ block n 0 :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val,by
    change i.val < 0+n+1+1
    rw [Nat.zero_add]
    exact i.isLt⟩,fun _ _ h => h⟩

theorem single_val (i : Idx (0+n+1)) : (val (single n) i).val = i.val := by
  rcases blocks (p:=n) (n:=0) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [single,cases_front];rfl
  rw [single,cases_back]
  fin_cases j
  rfl

theorem single_unpack (n : ℕ) : single n ≫ unpack n = 𝟙 _ := by
  ext i : 3
  exact Fin.ext (single_val (n:=n) i)

theorem unpack_single (n : ℕ) : unpack n ≫ single n = 𝟙 _ := by
  ext i : 3
  exact Fin.ext (single_val (n:=n) ((unpack n).toOrderHom i))

theorem unpack_pull (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Right.extend f ≫ unpack n = unpack m ≫ both f (𝟙 ⦋0⦌) := by
  calc
    _ = unpack m ≫ (single m ≫ Right.extend f) ≫ unpack n := by
      rw [assoc (single m),←assoc (unpack m),unpack_single,id_comp]
    _ = _ := by rw [←single_pull,assoc (both _ _),single_unpack,comp_id]

def ofJoin {f : S ⟶ K} (x : ConeData f 0) : EndCap f where
  top := x.tip
  add := fun {n} a => K.map (unpack n).op (x.cells.app _ a)
  head := by
    intro n a
    rw [← FunctorToTypes.map_comp_apply,← op_comp,←single_front,assoc,single_unpack,comp_id]
    exact congrFun (NatTrans.congr_app x.base _) a
  tail := by
    intro n a
    rw [← FunctorToTypes.map_comp_apply,← op_comp,←single_back,assoc,single_unpack,comp_id]
    exact congrFun (NatTrans.congr_app x.tail _) a
  pull := by
    intro n m f a
    rw [FunctorToTypes.naturality]
    change K.map (unpack m).op (K.map (both f (𝟙 _)).op _) = _
    rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,←op_comp,←op_comp,unpack_pull]
    rfl

theorem join_iff : FiniteCones K ↔
    ∀ {L : SSet.{u+1}}, Finite (Core L) → ∀ f : L ⟶ K, Nonempty (ConeData f 0) :=
  ⟨fun h _ a f => ⟨(h a f).some.baseCone (𝟙 _)⟩, fun h _ a f => ⟨ofJoin (h a f).some⟩⟩

/-- Countability only concerns the nondegenerate simplices of the index.
One ray tests every target and every coherent diagram simultaneously. -/
theorem final_ray [SSet.Quasicategory K] (q : Countable (Σ n, K.nonDegenerate n))
    (h : ∀ {L : SSet.{u+1}}, Finite (Σ n, L.nonDegenerate n) → ∀ f : L ⟶ K,
      Nonempty (ConeData f 0)) :
    ∃ a : naturals ⟶ K, ∀ {X : SSet.{u+1}} [SSet.Quasicategory X] (d : K ⟶ X),
      (∀ x : ConeData d 0, IsColimitVertex d x ↔
        IsColimitVertex (a ≫ d) ((Cocones.restrict a rfl).app _ x)) ∧
      ∀ v : ConeData (a ≫ d) 0, IsColimitVertex (a ≫ d) v →
        ∃ x : ConeData d 0, IsColimitVertex d x ∧ x.tip = v.tip := by
  obtain ⟨R⟩ := resolution (join_iff.mpr h) q
  exact ⟨R.ray,fun d => ⟨R.initial_iff d,R.realize d⟩⟩

end GLCFoundations.Rungs
