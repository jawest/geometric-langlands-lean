import GLCProjectiveCubicAutomorphisms

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! Scalar composition, horizontality, and the reduction-preserving
horizontal trivialization in the given two-chart presentation. -/
variable {s t r : Weights R}

theorem read_comp (f : glued s ≅ glued t) (g : glued t ≅ glued r) (i : Side.{u}) :
    read (f ≪≫ g) i = read f i * read g i := by
  apply (read_iff (f ≪≫ g) (fun j => read f j * read g j) i).mpr
  rw [Iso.trans_hom,Category.assoc,(read_iff g (read g) i).mp rfl,← Category.assoc,
    (read_iff f (read f) i).mp rfl,Category.assoc]
  unfold component
  dsimp only
  rw [← Functor.map_comp,mul_comm (read f i),Units.val_mul,Effective.scale_mul]

theorem scalar_mul (s : Weights R) (c d : Rˣ) :
    scalar s (c*d) = scalar s c ≪≫ scalar s d := by
  apply read_injective
  funext i
  rw [read_comp,scalar_read,scalar_read,scalar_read,map_mul]

open Cohomology
variable (k : Type u) [Field k] [Algebra k R]
variable {x : (LaurentPolynomial R)ˣ} {w : R[X] × R[X]}

def Horizontal (h : Compatible x w) {y : (LaurentPolynomial R)ˣ} {v : R[X] × R[X]}
    (g : Compatible y v) (f : glued (line x) ≅ glued (line y))
    (q : glued (form x) ≅ glued (form y)) : Prop :=
  nabla k h ≫ Effective.forgetMap q.hom =
    Effective.forgetMap f.hom ≫ nabla k g

theorem scalar_horizontal (h : Compatible x w) (c : Rˣ) :
    Horizontal k h h (scalar (line x) c) (scalar (form x) c) := by
  refine Effective.natural (covariance k h) (covariance k h)
    (align (scalar_square (line x) c)) (align (scalar_square (form x) c)) ?_
  apply Effective.direct_exchange (chart R)
    (fun _ => Effective.scale (const c).val) (chartOp k w) (chartOp k w)
  intro i
  apply Effective.scale_op
  intro m
  have z : δ k i (const c).val = 0 := by
    cases i
    · exact derivative_C
    · exact (congrArg Neg.neg (derivative_C (a := c.val))).trans neg_zero
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,z]
  ring

theorem automorphisms (h : Compatible x w) (I : Ideal R) (f : glued (line x) ≅ glued (line x)) :
    Preserves I f ↔ ∃! c : Rˣ, c.val - 1 ∈ I ∧ f = scalar (line x) c ∧
      Horizontal k h h f (scalar (form x) c) := by
  obtain ⟨a,rfl⟩ := (scalars (line x)).surjective f
  change Preserves I (scalar (line x) a) ↔ _
  rw [reduction]
  exact ⟨fun e => ⟨a,⟨e,rfl,scalar_horizontal k h a⟩,fun b hb =>
    (scalars _).injective hb.2.1.symm⟩,fun ⟨b,hb,_⟩ =>
      (reduction _ _ _).mp (hb.2.1.symm ▸ (reduction _ _ b).mpr hb.1)⟩

variable {I : Ideal R}
theorem rigidity (e : IsNilpotent I) (small : Small I (x.val - 1)) (h : Compatible x w) :
    ∃ (f : glued (line x) ≅ glued (line 1)) (q : glued (form x) ≅ glued (form 1)),
      Horizontal k h trivial f q ∧ Preserves I f ∧ Preserves I q ∧
      read f = read q ∧ origin (read f Side.zero) = 1 := by
  obtain ⟨u,v,a,b,c,g⟩ := normalized_gauge e small
  have hf : read (onLine g) = factors u v := read_iso (line_square g)
  have hq : read (onForms g) = factors u v := read_iso (form_square g)
  have p : ∀ i, Near I (factors u v i) := by
    intro i
    cases i
    · exact b
    · exact c
  refine ⟨onLine g,onForms g,horizontal k h g,?_,?_,hf.trans hq.symm,?_⟩
  · rwa [preserves_iff,hf]
  · rwa [preserves_iff,hq]
  · rw [hf]
    exact a

theorem framed_unique (f g : glued s ≅ glued t)
    (h : origin (read f Side.zero) = origin (read g Side.zero)) : f = g := by
  obtain ⟨a,ha⟩ := (scalars t).surjective (f.symm ≪≫ g)
  have e : f ≪≫ scalar t a = g := by
    change scalar t a = _ at ha
    rw [ha]
    simp
  rw [← e, read_comp,scalar_read,map_mul,origin_const] at h
  have p : a = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
  rw [← e]
  apply read_injective
  funext i
  rw [read_comp, scalar_read,p,map_one,mul_one]

end
end GLC1.ProjectiveLine.Cubic
