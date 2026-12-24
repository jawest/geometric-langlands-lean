import GLCAmitsurBarCycles

/-! The obstruction to extending a two-skeleton across a fixed triple depends
only on its class in the actual degree-zero cohomology of the three columns. -/
open CategoryTheory
namespace GLCAmitsurBarClass
open GLCAmitsurCohomologyRows GLCAmitsurNaturalityTriple GLCAmitsurBarTwo GLCAmitsurBarCycles
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {A : Type u} [CommRing A] {J : Type v} [Category.{w} J]
variable (D E : J ⥤ Complex A)

abbrev middle := (bar D E).sc' (-1) 0 1

def homologyIso : (bar D E).homology 0 ≅ (middle D E).moduleCatHomology :=
  (bar D E).homologyIsoSc' (-1) 0 1 (ComplexShape.prev_eq' _ (by decide))
    (ComplexShape.next_eq' _ (by decide)) ≪≫ (middle D E).moduleCatHomologyIso

variable {D E}

def classOf (x : Family D E) : (bar D E).homology 0 :=
  (homologyIso D E).inv ((middle D E).moduleCatHomologyπ (encode x))

theorem class_eq (x y : Family D E) : classOf x = classOf y ↔
    ∃ u : part D E (-1), delta D E (-1) u = pack x - pack y := by
  have hi := (ModuleCat.mono_iff_injective (homologyIso D E).inv).mp inferInstance
  unfold classOf
  rw [hi.eq_iff]
  change (Submodule.Quotient.mk (encode x) :
    Cycles D E ⧸ LinearMap.range (middle D E).moduleCatToCycles) =
    Submodule.Quotient.mk (encode y) ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u, congrArg Subtype.val h⟩
  · rintro ⟨u,h⟩
    exact ⟨u, Subtype.ext h⟩

variable {i j k l : J} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l)

def hTwo (D E : J ⥤ Complex A) :
    Pairs D E →ₗ[A] Entries (D.obj i) (E.obj l) where
  toFun z := pre (D.map a) (z j k l b c) - z i k l (a ≫ b) c +
    z i j l a (b ≫ c) - post (E.map c) (z i j k a b)
  map_add' z y := by simp only [Pi.add_apply, map_add]; abel
  map_smul' r z := by simp only [Pi.smul_apply, map_smul, smul_add, smul_sub, RingHom.id_apply]

theorem hTwo_hOne (z : Arrows D E) : hTwo a b c D E (hOne D E z) = 0 := by
  funext m n
  simp only [hTwo, hOne, pre, post, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.add_apply, Pi.zero_apply, Preadditive.comp_add, Preadditive.comp_sub,
    Preadditive.add_comp, Preadditive.sub_comp, Functor.map_comp,
    HomologicalComplex.comp_f, Category.assoc]
  abel

/-- Taking the next alternating face sends a total boundary to an actual
degree −3 boundary. The arrow correction cancels. -/
theorem hTwo_delta (u : part D E (-1)) :
    hTwo a b c D E (delta D E (-1) u).val.2.2 =
      vertical true (hTwo a b c D E u.val.2.2) := by
  change hTwo a b c D E ((fun i j k a b => vertical true (u.val.2.2 i j k a b)) -
    hOne D E u.val.2.1) = _
  rw [map_sub, hTwo_hOne, sub_zero]
  simp only [hTwo, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, vert_pre, vert_post]

variable (x y : Family D E)

/-- Change a ternary filler by a specified total chain homotopy. This
also permits the objectwise chain maps themselves to change. -/
def move (u : part D E (-1)) (h : delta D E (-1) u = pack x - pack y)
    (e : Tetrahedron y.binary a b c) : Tetrahedron x.binary a b c where
  hom m n := hTwo a b c D E u.val.2.2 m n + e.hom m n
  zero m n hn := by
    have hz : ∀ i j k a b, u.val.2.2 i j k a b m n = 0 :=
      fun _ _ _ _ _ => u.property.2.2.1 _ _ _ _ _ m n (by omega)
    simp [hTwo, pre, post, hz, e.zero _ _ hn]
  comm q := by
    have hd := hTwo_delta a b c u
    rw [h] at hd
    change hTwo a b c D E ((coordinates x).2.2 - (coordinates y).2.2) = _ at hd
    rw [map_sub] at hd
    have hm := congrFun (congrFun hd (q+2)) q
    change defect x.binary a b c (q+2) q - defect y.binary a b c (q+2) q =
      dThree (hTwo a b c D E u.val.2.2) (q+2) q at hm
    rw [← sub_add_cancel (defect x.binary a b c (q+2) q) (defect y.binary a b c (q+2) q),
      hm, e.comm]
    simp only [dThree, Preadditive.add_comp, Preadditive.comp_add]
    abel

theorem fill_iff (h : classOf x = classOf y) :
    Nonempty (Tetrahedron x.binary a b c) ↔ Nonempty (Tetrahedron y.binary a b c) := by
  obtain ⟨u,hu⟩ := (class_eq x y).mp h
  obtain ⟨v,hv⟩ := (class_eq y x).mp h.symm
  exact ⟨Nonempty.map (move a b c y x v hv), Nonempty.map (move a b c x y u hu)⟩

/-- Every class of the truncated complex has a representative by actual
object maps, chosen squares and chosen binary witnesses. -/
theorem class_surjective : Function.Surjective (classOf (D := D) (E := E)) := by
  intro c
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective (middle D E).moduleCatHomologyπ).mp inferInstance
      ((homologyIso D E).hom c)
  refine ⟨decode z, ?_⟩
  unfold classOf
  rw [encode_decode, hz]
  exact congrArg (fun f : (bar D E).homology 0 ⟶ (bar D E).homology 0 => f c)
    (homologyIso D E).hom_inv_id

end
end GLCAmitsurBarClass
