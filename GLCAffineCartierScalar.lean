import GLCAffineCartierLocalFunctors

/-!
# Scalar extension commutes with restriction to the punctured line

The comparison is determined by the kernel comparison and the Cartier
unit and counit. We give it in the direction from Laurent pullback to
localized polynomial pullback. Its inverse gives the other direction.
-/

open CategoryTheory Polynomial
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

section
variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
  (e : C ≌ D) (d : C' ≌ D') (L : C ⥤ C') (R : D ⥤ D')
  (b : e.inverse ⋙ L ≅ R ⋙ d.inverse)

private def insertIso : L ≅ e.functor ⋙ R ⋙ d.inverse :=
  NatIso.ofComponents (fun M => L.mapIso (e.unitIso.app M) ≪≫ b.app (e.functor.obj M)) (by
    intro M N f
    change L.map f ≫ L.map (e.unit.app N) ≫ b.hom.app _ =
      (L.map (e.unit.app M) ≫ b.hom.app _) ≫ d.inverse.map (R.map (e.functor.map f))
    have h := b.hom.naturality (e.functor.map f)
    simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h
    have t := e.unit.naturality f
    simp only [Functor.id_map, Functor.comp_map] at t
    rw [← Category.assoc, ← L.map_comp, t, L.map_comp, Category.assoc, h, Category.assoc])

private def mateIso : L ⋙ d.functor ≅ e.functor ⋙ R :=
  NatIso.ofComponents (fun M =>
    d.functor.mapIso ((insertIso e d L R b).app M) ≪≫ d.counitIso.app (R.obj (e.functor.obj M))) (by
      intro M N f
      let i := insertIso e d L R b
      change d.functor.map (L.map f) ≫ d.functor.map (i.hom.app N) ≫ d.counit.app _ =
        (d.functor.map (i.hom.app M) ≫ d.counit.app _) ≫ R.map (e.functor.map f)
      have h := i.hom.naturality f
      simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h
      rw [← Category.assoc, ← d.functor.map_comp, h, d.functor.map_comp, Category.assoc,
        ← Functor.comp_map, d.counit.naturality, Category.assoc]
      rfl)

private theorem mate_unit (M : C) :
    d.unit.app (L.obj M) ≫ d.inverse.map ((mateIso e d L R b).hom.app M) =
      L.map (e.unit.app M) ≫ b.hom.app (e.functor.obj M) := by
  let i := (insertIso e d L R b).hom.app M
  change d.unit.app _ ≫ d.inverse.map (d.functor.map i ≫ d.counit.app _) = i
  erw [d.inverse.map_comp, ← Category.assoc, ← Functor.comp_map,
    ← d.unit.naturality i, Category.assoc, Functor.id_map,
    d.unit_inverse_comp, Category.comp_id]

private theorem mate_counit (P : D) :
    (mateIso e d L R b).hom.app (e.inverse.obj P) ≫ R.map (e.counit.app P) =
      d.functor.map (b.hom.app P) ≫ d.counit.app (R.obj P) := by
  let i := (insertIso e d L R b).hom.app (e.inverse.obj P)
  have hi : i ≫ d.inverse.map (R.map (e.counit.app P)) = b.hom.app P := by
    change (L.map (e.unit.app (e.inverse.obj P)) ≫ b.hom.app _) ≫ _ = _
    have h := b.hom.naturality (e.counit.app P)
    simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h
    erw [Category.assoc, ← h, ← Category.assoc, ← L.map_comp,
      e.unit_inverse_comp, L.map_id, Category.id_comp]
  change (d.functor.map i ≫ d.counit.app _) ≫ _ = _
  have h := d.counit.naturality (R.map (e.counit.app P))
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h
  rw [Category.assoc, ← h, ← Category.assoc, ← d.functor.map_comp, hi]

end

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "E₀" => equivalence k p
local notation "E₁" => onOpen k p

/-- Both sides carry the actual connections and arrows are horizontal. -/
def scalarIso : baseOpen k ⋙ (E₁).functor ≅ (E₀).functor ⋙ diffOpen k p :=
  mateIso (E₀) (E₁) (baseOpen k) (diffOpen k p) (kernelIso k p)

theorem local_unit (M : ModuleCat.{u} k[X]) :
    (E₁).unit.app ((baseOpen k).obj M) ≫ (E₁).inverse.map ((scalarIso k p).hom.app M) =
      (baseOpen k).map ((E₀).unit.app M) ≫ (kernelIso k p).hom.app ((E₀).functor.obj M) :=
  mate_unit (E₀) (E₁) (baseOpen k) (diffOpen k p) (kernelIso k p) M

theorem local_counit (P : Differential k p) :
    (scalarIso k p).hom.app ((E₀).inverse.obj P) ≫ (diffOpen k p).map ((E₀).counit.app P) =
      (E₁).functor.map ((kernelIso k p).hom.app P) ≫ (E₁).counit.app ((diffOpen k p).obj P) :=
  mate_counit (E₀) (E₁) (baseOpen k) (diffOpen k p) (kernelIso k p) P

end
end GLCAffineCartier.Punctured
