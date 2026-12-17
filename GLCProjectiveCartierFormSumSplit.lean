import GLCProjectiveCartierFormSumBasis
import GLCProjectiveCartierFormSumLine
import GLCProjectiveCartierSummandSum

/-! The actual biproduct in scheme modules. Its columns are the signed
form bases, glued along the transported equalizer transitions. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.FormSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "F₀" => upstairs k p 1
local notation "F₁" => upstairs k p X

def family : PowerSum.ModeBasis k p F₁ (weight p) :=
  ⟨basis k p, commonBasis k p, basis_res k p⟩

abbrev line (i : Fin p) := Equalizer.sheaf k (weight p i)

def lineIso (i : Fin p) : line k p i ≅ (PowerSum.modeAt k (weight p i)).glued :=
  PowerSum.twistIso k (weight p i) (by unfold weight; split <;> decide)

def modes : Limits.Bicone (line k p) :=
  PowerSum.assemble p (Global.comparison k p X) (lineIso k p)
    (fun i => ((family k p).insert i).globalMap) (fun i => ((family k p).project i).globalMap)
    (family k p).diagonal (family k p).off_diagonal

theorem modes_total :
    ∑ i, (modes k p).π i ≫ (modes k p).ι i = 𝟙 (Global.term k p X) :=
  PowerSum.complete p (Global.comparison k p X) (lineIso k p)
    (fun i => ((family k p).insert i).globalMap) (fun i => ((family k p).project i).globalMap)
    (PowerSum.totalOf k p F₁ (fun i => PowerSum.modeAt k (weight p i))
      (family k p).project (family k p).insert (family k p).reconstruction)

def universal : (modes k p).IsBilimit :=
  isBilimitOfTotal (modes k p) (modes_total k p)

theorem exists_biproduct : HasBiproduct (line k p) :=
  hasBiproduct_of_total (modes k p) (modes_total k p)

attribute [local instance] exists_biproduct PowerSum.exists_biproduct

def splitting : Global.term k p X ≅ ⨁ (line k p) :=
  biproduct.uniqueUpToIso _ (universal k p)

def twistSplitting :
    (push (Global.power k p)).obj (Equalizer.sheaf k (-2)) ≅ ⨁ (line k p) :=
  (pushedLine k p).symm ≪≫ splitting k p

theorem splitting_projection (i : Fin p) :
    (splitting k p).hom ≫ biproduct.π (line k p) i = (modes k p).π i :=
  biproduct.lift_π (modes k p).π i

theorem splitting_inclusion (i : Fin p) :
    biproduct.ι (line k p) i ≫ (splitting k p).inv = (modes k p).ι i :=
  biproduct.ι_desc (modes k p).ι i

/-- Express the function splitting on the domain of the checked pushD. -/
def source : Global.term k p 1 ≅ ⨁ (PowerSum.line k p) :=
  Global.comparison k p 1 ≪≫ (PowerSum.pushIso k p).symm ≪≫ PowerSum.splitting k p

end
end GLC1.ProjectiveLine.Cartier.FormSum
