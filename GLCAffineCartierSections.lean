import GLCAffineCartierGerms

/-! Operators on actual tilde sections, with restriction and nilpotence. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat GLCAffineTildeHomUnique
namespace GLCAffineCartier.Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

abbrev Sec {Y : Scheme.{u}} (F : Y.Modules) (U : Y.Opens) := ↑(F.val.obj (op U))

/-- An additive operator on a sheaf, required to commute with restrictions. -/
structure SectionOp {Y : Scheme.{u}} (F : Y.Modules) where
  app : ∀ U : Y.Opens, Sec F U →+ Sec F U
  res : ∀ {U V : Y.Opens} (i : V ⟶ U) (x : Sec F U),
    app V (F.val.map i.op x) = F.val.map i.op (app U x)

variable {R : Type u} [CommRing R] {p : ℕ} [NeZero p] (M : ModuleCat.{u} R)
  (D : Operator R p M)
local notation "A" => Spec (CommRingCat.of R)
local notation "S" q => Ideal.primeCompl (PrimeSpectrum.asIdeal q)
local notation "f" q => LocalizedModule.mkLinearMap (S q) M

def operate (U : (A).Opens) (x : Sec (tilde M) U) : Sec (tilde M) U :=
  ⟨fun q => D.value (S q.1) (f q.1) (x.1 q), fun q => by
    obtain ⟨V, hv, i, m, s, e⟩ := x.2 q
    refine ⟨V, hv, i, D.op (s ^ (p - 1) • m), s ^ p, fun t => ?_⟩
    let a : S t.1 := ⟨s, (e t).1⟩
    refine ⟨show s ^ p ∈ S t.1 from pow_mem a.property _, ?_⟩
    apply D.cleared (S t.1) (f t.1) a
    rw [map_smul, ← (e t).2]
    exact (Operator.raise p s (x.1 (i t))).symm⟩

def action : SectionOp (tilde M) where
  app U := {
    toFun := operate M D U
    map_zero' := by
      have h : operate M D U (0 + 0) = operate M D U 0 + operate M D U 0 :=
        Subtype.ext (funext fun q => D.add (S q.1) (f q.1) 0 0)
      rw [zero_add] at h
      exact (add_left_cancel ((add_zero _).trans h).symm)
    map_add' := fun x y => Subtype.ext (funext fun q =>
      D.add (S q.1) (f q.1) (x.1 q) (y.1 q)) }
  res _ _ := rfl

theorem action_numerator (U : (A).Opens) (m : M) :
    (action M D).app U (numerator M U m) = numerator M U (D.op m) :=
  Subtype.ext (funext fun q => D.numerator (S q.1) (f q.1) m)

theorem action_nil (h : ∀ m, D.op^[p] m = 0) (U : (A).Opens) (x : Sec (tilde M) U) :
    ((action M D).app U)^[p] x = 0 := by
  apply Subtype.ext
  funext q
  have r : Function.Semiconj (fun t : Sec (tilde M) U => t.1 q) ((action M D).app U)
      (D.value (S q.1) (f q.1)) := fun _ => rfl
  exact (r.iterate_right p x).trans (D.nil _ _ h _)

def Powers {F : (A).Modules} (p : ℕ) (d : SectionOp F) : Prop :=
  ∀ (U : (A).Opens) (a : R) (x : Sec F U),
    d.app U (StructureSheaf.toOpen R U (a ^ p) • x) =
      StructureSheaf.toOpen R U (a ^ p) • d.app U x

theorem action_power : Powers (R := R) p (action M D) := by
  intro U a x
  apply Subtype.ext
  funext q
  change D.value (S q.1) (f q.1) (algebraMap R (Localization.AtPrime q.1.asIdeal)
      (a ^ p) • x.1 q) =
    algebraMap R (Localization.AtPrime q.1.asIdeal) (a ^ p) • D.value (S q.1) (f q.1) (x.1 q)
  rw [algebraMap_smul, algebraMap_smul, D.smul]

end
end GLCAffineCartier.Regular
