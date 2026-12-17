import GLCAffineCartierFlatRecovery

/-! The transition reconstructed from the chart restrictions of an
isomorphic realization agrees with its original backward transition.
This proves necessity of the overlap test. -/

open CategoryTheory AlgebraicGeometry GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Recovery
open Punctured TwoChart Geometry Regular Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

private theorem same_frame {A B : Type*} [Category A] [Category B] (L : A ⥤ B)
    {M F G : A} {N : B} (f : M ≅ F) (g : M ≅ G)
    (a : L.obj F ≅ N) (b : L.obj G ≅ N)
    (h : L.map g.hom ≫ b.hom = (L.mapIso f ≪≫ a).hom) :
    Full.inFrame L a b (f.inv ≫ g.hom) = 𝟙 N := by
  rw [Full.inFrame, L.map_comp, Category.assoc, h, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc (L.map f.inv), ← L.map_comp, Iso.inv_hom_id, L.map_id,
    Category.id_comp, Iso.inv_hom_id]

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p] {M : (model k).Modules}
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

private theorem chart_id (C : Chart (baseOpen k)) : chartArrow (𝟙 C) = 𝟙 (chartSheaf C) :=
  (GLCAffineTildeFunctor.tildeFunctor (Polynomial k)).map_id _

theorem read_back (P : Modules k) (f : M ≅ sheaf P) :
    let a := (pull j₀).mapIso f ≪≫ recoverZero P
    let b := (pull j₁).mapIso f ≪≫ recoverInfinity P
    let e := (assembled_frames P.zero P.infinity a b).choose
    ∀ x : P.infinity.overlap.obj, e x = reverseChange P x := by
  intro a b e x
  obtain ⟨g, h₀, h₁⟩ := (assembled_frames P.zero P.infinity a b).choose_spec
  let Q := pair P.zero P.infinity e
  have u : Full.zeroPart (P := P) (Q := Q) (f.inv ≫ g.hom) = chartArrow (𝟙 P.zero) :=
    (same_frame (pull j₀) f g (recoverZero P) (recoverZero Q) h₀).trans (chart_id _).symm
  have v : Full.infinityPart (P := P) (Q := Q) (f.inv ≫ g.hom) = chartArrow (𝟙 P.infinity) :=
    (same_frame (pull j₁) f g (recoverInfinity P) (recoverInfinity Q) h₁).trans (chart_id _).symm
  have t := Full.restrictions_compatible (P := P) (Q := Q) (f.inv ≫ g.hom)
  rw [u, v] at t
  exact (Full.extend_reverse (P := P) (Q := Q) (𝟙 P.zero) (𝟙 P.infinity)
    (Full.recovered_numerators (P := P) (Q := Q) (𝟙 P.zero) (𝟙 P.infinity) t) x).symm

theorem compatible_of_iso (P : Connections k p) (f : M ≅ sheaf (forgetPair P)) :
    Compatible P.zero P.infinity ((pull j₀).mapIso f ≪≫ recoverZero (forgetPair P))
      ((pull j₁).mapIso f ≪≫ recoverInfinity (forgetPair P)) := by
  intro x
  have h := read_back (forgetPair P) f
  have c := (show DifferentialChange P.infinity.overlap P.zero.overlap from P.backward).chain x
  exact (h (P.infinity.overlap.obj.conn.op x)).trans (c.trans
    (congrArg (fun z : P.zero.overlap.obj.carrier =>
      -(Polynomial.X : Polynomial k) ^ 2 • P.zero.overlap.obj.conn.op z) (h x).symm))

end
end GLCAffineCartier.Recovery
