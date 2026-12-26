import GLCJetOverlapMaps

/-! Base change of the actual three-point jets to any supplied model of a
principal open. All three points agree with their localized versions. -/
namespace GLCJet.Law
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1750
set_option synthInstance.maxHeartbeats 220000

open TripleChart Overlap
variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (d : ℕ)

def pt (i : Fin 3) : R →+* Jets k R d := ((q k R d).comp (pointAt k R i)).toRingHom

theorem pt_ext {S : Type} [CommRing S] {f g : Jets k R d →+* S}
    (h : ∀ i r, f (pt k R d i r) = g (pt k R d i r)) : f = g :=
  jet_ext k R d (h 0) (h 1) (h 2)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem pt_map [Algebra A B] [IsScalarTower k A B] (i : Fin 3) (a : A) :
    triple k A B d (pt k A d i a) = pt k B d i (algebraMap A B a) :=
  congrArg (q k B d) (Overlap.point k A B i a)

def threeAlong (f : A →ₐ[k] B) : Jets k A d →+* Jets k B d :=
  letI := f.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  triple k A B d

theorem three_pt (f : A →ₐ[k] B) (i : Fin 3) (a : A) :
    threeAlong k d f (pt k A d i a) = pt k B d i (f a) := by
  letI := f.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  exact pt_map k d i a

theorem three_back (e : A ≃ₐ[k] B) :
    (threeAlong k d e.symm.toAlgHom).comp (threeAlong k d e.toAlgHom) = RingHom.id _ := by
  apply pt_ext k A d
  intro i a
  simp only [RingHom.comp_apply,three_pt,AlgEquiv.coe_algHom,
    AlgEquiv.symm_apply_apply,RingHom.id_apply]

def threeEquiv (e : A ≃ₐ[k] B) : Jets k A d ≃+* Jets k B d :=
  RingEquiv.ofRingHom (threeAlong k d e.toAlgHom) (threeAlong k d e.symm.toAlgHom)
    (three_back k d e.symm) (three_back k d e)

variable (A) [Algebra R A] [IsScalarTower k R A]
theorem local_triple (a : R) [IsLocalization.Away a A] :
    letI := (triple k R A d).toAlgebra
    IsLocalization.Away (pt k R d 0 a) (Jets k A d) := by
  letI := (triple k R A d).toAlgebra
  let e := IsLocalization.algEquiv (.powers a) (Localization.Away a) A
  let b := e.restrictScalars k
  let t := (localizationEquiv k R d a).trans (threeEquiv k d b)
  have h : t.toRingHom.comp (source k R d a).toRingHom = triple k R A d := by
    apply pt_ext k R d
    intro i r
    change threeAlong k d b.toAlgHom
      (forward k R d a (source k R d a (q k R d (pointAt k R i r)))) = _
    rw [forward_pointAt,pt_map]
    exact (three_pt k d b.toAlgHom i (base k R a r)).trans (congrArg (pt k A d i) (e.commutes r))
  change IsLocalization.Away (x0 k R d a) (Jets k A d)
  exact IsLocalization.isLocalization_of_algEquiv (.powers (x0 k R d a))
    (show Loc k R d a ≃ₐ[Jets k R d] Jets k A d from
      { t with commutes' := fun r => DFunLike.congr_fun h r })

end
end GLCJet.Law
