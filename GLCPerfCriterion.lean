import GLCPerfSquares

/-! # The square and finite-diagram criteria for the full perfect subcategory -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve
variable {k : Type u} [Field k]
local notation "V" => ModuleCat k
local notation "Ch" => SquareTotal.Ch k
open SimplicialCategory Square
open scoped ZeroObject
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "N" => Square.FieldNerve k
variable {A B C : CochainComplex (ModuleCat.{u} k) ℤ}

variable (Q : Diagram (nerve k))

theorem pushout_iff : Square.IsPushout Q ↔ Square.IsPushout (Q ≫ inclusion k) := by
  refine ⟨fun q => ?_,embedding.push Q⟩
  let S := nerve k
  let a := S.δ 2 (lo Q)
  let b := S.δ 2 (hi Q)
  have e (x : S _⦋2⦌) : S.δ 1 (S.δ 1 x) = S.δ 1 (S.δ 2 x) :=
    congrFun (S.δ_comp_δ_self (i := (1 : Fin 2))) x
  have same : S.δ 1 a = S.δ 1 b := (e _).symm.trans ((congrArg (S.δ 1)
    (diagonal Q)).trans (e _))
  obtain ⟨R,t,r,h⟩ := pushout a b same
  let p := post (inclusion k) a b
  have s : Starts Q a b := ⟨rfl,rfl⟩
  exact (at_under (p.app _ (cocone s)) rfl rfl).mpr
    (preserve_initial p ((pushout_at t).mp r) ((pushout_at s).mp q)
      ((at_under (p.app _ (cocone t)) rfl rfl).mp h))

theorem pullback_iff : Square.IsPullback Q ↔ Square.IsPullback (Q ≫ inclusion k) := by
  refine ⟨fun q => ?_,embedding.pull Q⟩
  let S := nerve k
  let a := S.δ 0 (lo Q)
  let b := S.δ 0 (hi Q)
  have e (x : S _⦋2⦌) : S.δ 0 (S.δ 0 x) = S.δ 0 (S.δ 1 x) :=
    congrFun (S.δ_comp_δ_self (i := (0 : Fin 2))) x
  have same : S.δ 0 a = S.δ 0 b := (e _).trans ((congrArg (S.δ 0)
    (diagonal Q)).trans (e _).symm)
  obtain ⟨R,t,r,h⟩ := pullback a b same
  let p := pre (inclusion k) a b
  have s : Ends Q a b := ⟨rfl,rfl⟩
  exact (at_over (p.app _ (Square.cone s)) rfl rfl).mpr
    (preserve_final p ((pullback_at t).mp r) ((pullback_at s).mp q)
      ((at_over (p.app _ (Square.cone t)) rfl rfl).mp h))

theorem bicartesian : Square.IsPushout Q ↔ Square.IsPullback Q :=
  (pushout_iff Q).trans (((StableSquare.criterion k).bicartesian _).trans (pullback_iff Q).symm)

theorem criterion (k : Type u) [Field k] :
    StableSquare.Criterion (nerve k) (object zero) where
  quasi := quasi
  initial := pointed.1
  terminal := pointed.2
  pushouts a b h := by
    obtain ⟨R,t,r,_⟩ := pushout a b h
    exact ⟨R,t,r⟩
  pullbacks a b h := by
    obtain ⟨R,t,r,_⟩ := pullback a b h
    exact ⟨R,t,r⟩
  bicartesian := bicartesian

theorem finite (k : Type u) [Field k] :
    Cones.FiniteCriterion (nerve k) (object zero) := Cones.upgrade (criterion k)

end GLCFoundations.PerfectNerve
