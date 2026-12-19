import GLCWideRealize
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Wide
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Windows (Bounds part increasing flat)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {X Y A B T : Ch k}
  {i j l : J} {K : SSet.{u+1}} {g : shape J ⟶ ambient k}

open FieldStages (rigid model)

abbrev coeff (f : X ⟶ T) (n : ℤ) : X.homology n ⟶ T.X n :=
  (fieldCohomologyModelMap X ≫ f).f n

theorem invariant (ht : flat T) {f b : X ⟶ T} (h : gen f = gen b) (n : ℤ) :
    coeff f n = coeff b n :=
  congrArg (fun z => z.f n) (rigid (fun _ _ => rfl) ht
    (((mappingGen_eq_iff k _ _).mp h).some.compLeft (fieldCohomologyModelMap X)))

theorem pre (ht : flat T) (a : X ⟶ Y) (f : Y ⟶ T) (n : ℤ) :
    coeff (a ≫ f) n = homologyMap a n ≫ coeff f n := by
  have e : gen (fieldCohomologyModelProjection Y ≫ fieldCohomologyModelMap Y) = gen (𝟙 Y) :=
    (mappingGen_eq_iff k _ _).mpr ⟨(fieldCohomologyModelHomotopy Y).symm⟩
  have q : gen (a ≫ f) =
      gen (a ≫ fieldCohomologyModelProjection Y ≫ fieldCohomologyModelMap Y ≫ f) := by
    rw [← assoc (fieldCohomologyModelProjection Y),gen_comp a (_ ≫ f),
      gen_comp (_ ≫ _) f,e,← gen_comp,id_comp,← gen_comp]
  rw [invariant ht q,← component]
  change (fieldCohomologyModelMap X ≫ _).f n =
    (reduced a ≫ fieldCohomologyModelMap Y ≫ f).f n
  rw [reduced,assoc,assoc]

local notation "M" => FieldStages.Mod k
abbrev target (U : M) := zeroDifferentialComplex (fun _ : ℤ => U)

def put (n : ℤ) {U : M} (a : X.homology n ⟶ U) : X ⟶ target U :=
  fieldCohomologyModelProjection X ≫ (show model X ⟶ target U from {
    f i := if e : i = n then eqToHom (congrArg (fun j => X.homology j) e) ≫ a else 0
    comm' _ _ _ := comp_zero.trans zero_comp.symm })

theorem get_coeff (n : ℤ) {U : M} (a : X.homology n ⟶ U) (i : ℤ) :
    coeff (put n a) i = if e : i = n then eqToHom (congrArg (fun j => X.homology j) e) ≫ a else 0 := by
  rw [coeff,put,← assoc,fieldCohomologyModelMap_projection,id_comp]

theorem get_self (n : ℤ) {U : M} (a : X.homology n ⟶ U) : coeff (put n a) n = a := by
  rw [get_coeff,dif_pos rfl,eqToHom_refl,id_comp]

theorem put_naturality (n : ℤ) {U : M} (a : X ⟶ Y)
    (b : Y.homology n ⟶ U) (c : X.homology n ⟶ U) (h : homologyMap a n ≫ b = c) :
    gen (a ≫ put n b) = gen (put n c) := by
  apply Windows.on_model
  ext1 i
  change coeff (a ≫ put n b) i = coeff (put n c) i
  rw [pre (fun _ _ => rfl)]
  by_cases e : i = n
  · subst i
    rw [get_self,get_self,h]
  rw [get_coeff,get_coeff,dif_neg e,dif_neg e,comp_zero]

def values (g : shape J ⟶ ambient k) (n : ℤ) : J ⥤ M where
  obj j := (stage g j).homology n
  map f := homologyMap (along g f) n
  map_id i := by rw [unit,homologyMap_id]
  map_comp f p := by rw [(pair g f p).some.homologyMap_eq,homologyMap_comp]

def result (x : ConeData g 0) (n : ℤ) : Cocone (values g n) where
  pt := (tip x).homology n
  ι := {
    app j := homologyMap (inc x j) n
    naturality := by
      intro i j f
      change homologyMap (along g f) n ≫ homologyMap (inc x j) n = homologyMap (inc x i) n ≫ 𝟙 _
      rw [← homologyMap_comp,comp_id,← (relation x f).some.homologyMap_eq] }

variable [IsFiltered J] {x : ConeData g 0} (hx : IsColimitVertex g x)
include hx

theorem exists_desc (n : ℤ) (s : Cocone (values g n)) :
    ∃ u : (tip x).homology n ⟶ s.pt, ∀ j, homologyMap (inc x j) n ≫ u = s.ι.app j := by
  let b : ∀ j, stage g j ⟶ target s.pt := fun j => put n (s.ι.app j)
  have hb : Compatible b := fun _ _ f => put_naturality _ _ _ _ (s.w f)
  obtain ⟨f,e⟩ := factor hx (fun _ _ => rfl) hb
  refine ⟨coeff f n,fun j => ?_⟩
  rw [← pre (fun _ _ => rfl),invariant (fun _ _ => rfl) (e j),get_self]

theorem unique (n : ℤ) {U : M} {p q : (tip x).homology n ⟶ U}
    (h : ∀ j, homologyMap (inc x j) n ≫ p = homologyMap (inc x j) n ≫ q) : p = q := by
  have e := detect hx (T := target U) (fun _ _ => rfl) (f := put n p) (b := put n q)
    (fun j => (put_naturality n (inc x j) p _ (h j)).trans
      (put_naturality n (inc x j) q _ rfl).symm)
  simpa only [get_self] using invariant (fun _ _ => rfl) e n

/-- The *actual* coherent legs induce an ordinary colimit in every degree. -/
def classes (hx : IsColimitVertex g x) (n : ℤ) : IsColimit (result x n) where
  desc s := (exists_desc hx n s).choose
  fac s j := (exists_desc hx n s).choose_spec j
  uniq s _ h := unique hx n (fun j => (h j).trans ((exists_desc hx n s).choose_spec j).symm)

end GLCFoundations.FilteredField.Wide
