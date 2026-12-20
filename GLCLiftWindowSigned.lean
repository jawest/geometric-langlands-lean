import GLCLiftWindowCriterion
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}

namespace Signed
open CochainComplex

inductive Token | star
inductive Sign | stay | plus | minus
open Sign

def latest : Sign → Sign → Sign
  | a,stay => a
  | _,b => b

instance cat : SmallCategory Token where
  Hom _ _ := Sign
  id _ := stay
  comp := latest
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

instance filtered : IsFiltered Token where
  nonempty := ⟨.star⟩
  cocone_objs _ _ := ⟨.star,stay,stay,trivial⟩
  cocone_maps _ _ _ _ := ⟨.star,plus,rfl⟩

abbrev Index := Finset (Set ℕ) × Token
abbrev labels := CategoryTheory.Prod.fst (Finset (Set ℕ)) Token

instance final : labels.Final := by
  apply CategoryTheory.Functor.final_of_exists_of_isFiltered
  · intro s;exact ⟨(s,.star),⟨𝟙 _⟩⟩
  intro x y f g
  exact ⟨y,𝟙 _,Subsingleton.elim _ _⟩

abbrev L := Telescope.Compact.Example.L
abbrev F : Set ℕ → Ch ℚ := fun _ => L
abbrev D := FieldStages.diagram F
abbrev disk := mappingCone (𝟙 L)
abbrev v : L ⟶ disk := mappingCone.inr (𝟙 L)
abbrev crush : Homotopy (𝟙 disk) 0 := mappingCone.homotopyToZeroOfId L

def fold (s : Finset (Set ℕ)) : D.obj s ⟶ L :=
  Sigma.desc (f:=FieldStages.family F s) fun _ => 𝟙 L

theorem natural {s t : Finset (Set ℕ)} (f : s ⟶ t) : D.map f ≫ fold t = fold s := by
  apply Sigma.hom_ext
  intro j
  change FieldStages.leg F s j ≫ D.map f ≫ _ = _
  rw [← assoc,FieldStages.transition]
  simp only [FieldStages.leg,fold,Sigma.ι_desc]

def send {s t : Finset (Set ℕ)} (f : s ⟶ t) : Sign → (D.obj s ⊞ disk ⟶ D.obj t ⊞ disk)
  | stay => biprod.map (D.map f) (𝟙 disk)
  | plus => biprod.lift (biprod.fst ≫ D.map f) (biprod.fst ≫ fold s ≫ v)
  | minus => biprod.lift (biprod.fst ≫ D.map f) (biprod.fst ≫ fold s ≫ (-v))

theorem projected {s t : Finset (Set ℕ)} (f : s ⟶ t) (z : Sign) :
    send f z ≫ biprod.fst = biprod.fst ≫ D.map f := by cases z <;> simp [send]

theorem multiply {s t r : Finset (Set ℕ)} (f : s ⟶ t) (g : t ⟶ r) (a b : Sign) :
    send (f ≫ g) (latest a b) = send f a ≫ send g b := by
  apply biprod.hom_ext
  · rw [assoc, projected g,← assoc,projected f,projected,assoc,D.map_comp]
  cases b
  · cases a <;> simp [send,latest]
  · rw [assoc,send.eq_2,biprod.lift_snd,← assoc,projected f,assoc,← assoc (D.map f),natural]
    exact (biprod.lift_snd _ _)
  rw [assoc,send.eq_3,biprod.lift_snd,← assoc,projected f,assoc,← assoc (D.map f),natural]
  exact (biprod.lift_snd _ _)

def thick : Index ⥤ Ch ℚ where
  obj x := D.obj x.1 ⊞ disk
  map f := send f.1 f.2
  map_id _ := by
    change biprod.map (D.map (𝟙 _)) (𝟙 disk) = 𝟙 _
    apply biprod.hom_ext <;> simp
  map_comp f g := multiply f.1 g.1 f.2 g.2

def π : thick ⟶ labels ⋙ D where
  app _ := biprod.fst
  naturality _ _ f := projected f.1 f.2

theorem quasi (x : Index) : QuasiIso (π.app x) := by
  have h : Homotopy (𝟙 (thick.obj x)) (π.app x ≫ biprod.inl) := by
    let Y := D.obj x.1
    simpa only [comp_id,comp_zero,zero_comp,add_zero,biprod.total] using
      (Homotopy.refl ((biprod.fst : Y ⊞ disk ⟶ Y) ≫ biprod.inl)).add
        ((crush.compLeft (biprod.snd : Y ⊞ disk ⟶ disk)).compRight (biprod.inr : disk ⟶ Y ⊞ disk))
  let e : HomotopyEquiv (thick.obj x) (D.obj x.1) :=
    ⟨π.app x,biprod.inl,h.symm,Homotopy.ofEq biprod.inl_fst⟩
  exact (fieldEdge_triangles_iff ℚ (π.app x)).mp
    ⟨mappingInverseTriangles ℚ e.hom e.inv e.homotopyHomInvId e.homotopyInvHomId⟩

end Signed

end GLCFoundations.LiftWindow
