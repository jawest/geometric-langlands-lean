import GLCSpectralCellInversion

/-!
# The ordinary period localization does not kill the free module

Degree −1 cohomology vanishes on both ends of the period map, hence
inverts it. It detects ε on A and 1 on A[1]. This gives a concrete
obstruction to exactness for the ordinary localization at s and the
quasi-isomorphisms, independently of any proposed triangulation.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits

def minusOne (K : Type u) [Field K] := translateFunctor (-1) K ⋙ hzeroFunctor K

theorem minusOne_qis (K : Type u) [Field K] : (qis K).IsInvertedBy (minusOne K) :=
  fun _ _ w hw => hzero_inverts K _ (translate_qis (-1) w hw)

theorem minusOne_point (K : Type u) [Field K] (n : ℕ) :
    Subsingleton ((minusOne K).obj (point K n)) := by
  have hz (x : z0 (translated (-1) (point K n))) : x = 0 := by
    have h := ((zdeg_iff (-1) _).mp x.property).1
    exact Subtype.ext ((shifted_degree n _ _).mp h (by omega))
  change Subsingleton (Hdeg (-1) (point K n))
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) a
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) b
  rw [hz x,hz y]

theorem minusOne_period (K : Type u) [Field K] : IsIso ((minusOne K).map (periodMap K)) := by
  haveI := minusOne_qis K _ (augmentation_qis K)
  haveI := minusOne_qis K _ (shiftedAug_qis K 1)
  have ha := (asIso ((minusOne K).map (augmentation K))).toEquiv.subsingleton_congr.mpr
    (minusOne_point K 0)
  have hb := (asIso ((minusOne K).map (shiftedAug K 1))).toEquiv.subsingleton_congr.mpr
    (minusOne_point K 1)
  apply (isIso_iff_bijective _).mpr
  exact ⟨fun _ _ _ => ha.elim _ _,fun _ => ⟨(0 : Hdeg (-1) (resolved K)),hb.elim _ _⟩⟩

theorem minusOne_system (K : Type u) [Field K] :
    (periodSystem K).IsInvertedBy (minusOne K) := by
  intro A B w hw
  rcases hw with hw|hw
  · exact minusOne_qis K _ hw
  · cases hw
    exact minusOne_period K

theorem minusOne_detect {x : X.V} (hx : x ∈ X.M.gr (-1)) (hne : x ≠ 0)
    (hd : ∀ t, X.M.diff t = 0) :
    (minusOne k).map (𝟙 X) ≠ (minusOne k).map (dgZero k X X) := by
  intro h
  let z : z0 (translated (-1) X) := ⟨x,(zdeg_iff _ _).mpr ⟨hx,hd x⟩⟩
  have he : (Submodule.Quotient.mk z : Hdeg (-1) X) = 0 := by
    have e := congrFun h (Submodule.Quotient.mk z)
    change (Submodule.Quotient.mk z : Hdeg (-1) X) =
      Submodule.Quotient.mk (cycleMap ((translateFunctor (-1) k).map (dgZero k X X)) z) at e
    rw [show cycleMap ((translateFunctor (-1) k).map (dgZero k X X)) z = 0 from
      Subtype.ext rfl,Submodule.Quotient.mk_zero] at e
    exact e
  obtain ⟨a,_,ha⟩ := (bdeg_iff _ z).mp ((Submodule.Quotient.mk_eq_zero _).mp he)
  exact hne (ha.symm.trans (hd a))

universe v w
variable (K : Type u) [Field K] {D : Type v} [Category.{w} D]
  (L : DG K ⥤ D) [L.IsLocalization (periodSystem K)]

theorem period_detect {A : DG K}
    (h : (minusOne K).map (𝟙 A) ≠ (minusOne K).map (dgZero K A A)) :
    L.map (𝟙 A) ≠ L.map (dgZero K A A) := by
  intro e
  let t := Localization.fac (minusOne K) (minusOne_system K) L
  apply h
  apply (cancel_epi (t.hom.app A)).mp
  rw [← t.hom.naturality,← t.hom.naturality,Functor.comp_map,Functor.comp_map,e]

theorem regular_survives :
    L.map (𝟙 (regular K)) ≠ L.map (dgZero K (regular K) (regular K)) :=
  period_detect K L (minusOne_detect (X := regular K)
    (generators K).2.1 (generators K).2.2.1 (fun _ => rfl))

theorem firstShift_survives :
    L.map (𝟙 (firstShift K)) ≠ L.map (dgZero K (firstShift K) (firstShift K)) := by
  apply period_detect K L
  apply minusOne_detect (X := firstShift K) (x := (1 : K[ε])) _ one_ne_zero (firstShift_d K)
  change (1 : K[ε]) ∈ part K (-1+1)
  rw [neg_add_cancel]
  exact (generators K).1

theorem regular_not_zero : ¬IsZero (L.obj (regular K)) :=
  fun h => regular_survives K L (h.eq_of_src _ _)

theorem periodCone_not_zero : ¬IsZero (L.obj (periodCone K)) := by
  haveI : IsIso (L.map (kernelLeg K)) :=
    Localization.inverts L (periodSystem K) _ (Or.inl (kernelLeg_qis K))
  intro hz
  exact firstShift_survives K L ((hz.of_iso (asIso (L.map (kernelLeg K)))).eq_of_src _ _)

theorem period_not_cellSystem : ¬(cellSystem K).IsInvertedBy L := by
  intro h
  let z := dgZero K (regular K) (regular K)
  haveI : IsIso (L.map z) := h z (Or.inr (.cone z .free .free))
  apply regular_survives K L
  apply (cancel_mono (L.map z)).mp
  rw [L.map_id,Category.id_comp,← L.map_comp]
  rfl

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

theorem period_triangle_not_distinguished
    (δ : L.obj (periodCone K) ⟶ (shiftFunctor D (1 : ℤ)).obj (L.obj (resolved K))) :
    Pretriangulated.Triangle.mk (L.map (periodMap K)) (L.map (coneLeg (periodMap K))) δ ∉
      Pretriangulated.distinguishedTriangles := by
  intro h
  exact periodCone_not_zero K L
    ((Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ h).mpr (period_iso K L))

theorem period_not_exact : ¬Nonempty (ConeRealization L) := by
  rintro ⟨h⟩
  exact period_not_cellSystem K L ((period_iff_cellSystem h).mp (period_iso K L))

end
end GLCSpectral
