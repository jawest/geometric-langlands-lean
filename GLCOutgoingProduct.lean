import GLCOutgoingStages

/-! # Restriction to individual summands gives a product -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "M" => Mod k
variable (T : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Outgoing
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open MappingFiber FiberCone
variable {L : Type u} {P : L → CochainComplex (ModuleCat.{u} k) ℤ} {q : Cofan P}

/-- Any family of simplices on the summands is allowed. -/
theorem sum_glue (h : IsColimit q) (n : ℕ) (z : ∀ j, simplex T (P j) n) :
    ∃! x : simplex T q.pt n, ∀ j, (res T (q.inj j) n).hom x = z j := by
  have e : ∀ i j (f : i ⟶ j),
      (res T ((Discrete.functor P).map f) n).hom (z j.as) = z i.as := by
    rintro ⟨i⟩ ⟨j⟩ f
    obtain rfl : i = j := Discrete.eq_of_hom f
    rw [Discrete.functor_map_id,res,Mapping.restrict_id]
    rfl
  obtain ⟨x,hx,ux⟩ := simplex_glue T h n (fun j => z j.as) e
  exact ⟨x,fun j => hx ⟨j⟩,fun y hy => ux y fun j => hy j.as⟩

abbrev factors (P : L → CochainComplex (ModuleCat.{u} k) ℤ) (j : L) :=
  mappingModule k (P j) T

def familyCone (s : Fan (factors T P)) :
    Cone ((Discrete.functor P).op ⋙ maps T) where
  pt := s.pt
  π := {
    app := fun j => s.proj j.unop.as
    naturality := by
      rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ f
      obtain rfl : j = i := Discrete.eq_of_hom f.unop
      have e : f = 𝟙 _ := Subsingleton.elim _ _
      rw [e,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,id_comp,comp_id] }

def familyFan (q : Cofan P) : Fan (factors T P) :=
  Fan.mk (mappingModule k q.pt T) (fun j => restrict k T (q.inj j))

def familyLimit (h : IsColimit q) : IsLimit (familyFan T q) := by
  let l := moduleLimit T h
  refine mkFanLimit (familyFan T q) (fun s => l.lift (familyCone T s)) ?_ ?_
  · intro s j
    change _ ≫ restrict k T (q.inj j) = _
    rw [← maps_restrict]
    exact l.fac (familyCone T s) (op ⟨j⟩)
  · intro s m hm
    refine l.uniq (familyCone T s) m ?_
    intro j
    have e := hm j.unop.as
    change m ≫ restrict k T (q.inj j.unop.as) = _ at e
    rw [← maps_restrict] at e
    exact e

def productIso (h : IsColimit q) :
    mappingModule k q.pt T ≅ ∏ᶜ factors T P :=
  (familyLimit T h).conePointUniqueUpToIso (productIsProduct _)

theorem product_π (h : IsColimit q) (j : L) :
    (productIso T h).hom ≫ Pi.π (factors T P) j = restrict k T (q.inj j) :=
  (productIsProduct (factors T P)).fac (familyFan T q) ⟨j⟩

theorem product_natural (h : IsColimit q) (f : T ⟶ B) :
    push k q.pt f ≫ (productIso B h).hom =
      (productIso T h).hom ≫ Limits.Pi.map (f := factors T P) (g := factors B P)
        (fun j => push k (P j) f) := by
  apply Pi.hom_ext
  intro j
  rw [assoc,assoc,product_π,Limits.Pi.map,limMap_π,← assoc,product_π]
  exact interchange T f (q.inj j)

end Outgoing
end GLCFoundations.FieldStages
