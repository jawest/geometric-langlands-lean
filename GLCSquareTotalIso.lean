import GLCSquareTotalMaps

/-! # The three coordinates of the total cone and its shifted identification -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SquareTotal
open FiberCone
open ConeRotation (pair pair_π pair_trace detect)
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {X W Y : CochainComplex A ℤ}
variable (a : X ⟶ W) (b : W ⟶ Y) (s : W ⟶ W) (hs : s ≫ s = 𝟙 W)
  (H : Cochain X Y (-1)) (h : δ (-1) 0 H = Cochain.ofHom (a ≫ s ≫ b))
  [HasHomotopyCofiber a] [HasHomotopyCofiber b]
local notation "U" => outMap a b s H h
local notation "V" => inMap a b s H h
variable [HasHomotopyCofiber (inMap a b s H h)]
  [HasHomotopyCofiber (outMap a b s H h)]
local notation "J" => Cochain.ofHom (total a b s hs H h)
local notation "L" => Cochain.ofHom (π U)
local notation "R" => mappingCone.snd V
local notation "S" => Cochain.ofHom s
local notation "B" => Cochain.ofHom (π b)

open mappingCone

theorem total_fst : ((J).comp L rfl).comp (fst a).1 (zero_add _) = (fst V).1 := by
  rw [total,lift_cochain,pair_π]
  apply (ext_cochain_from_iff V 0 1 rfl).mpr
  constructor
  · rw [← Cochain.comp_assoc_of_second_is_zero_cochain,front,inl_desc,inl_fst,inl_fst]
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain,← Cochain.ofHom_comp,front,
    inr_desc,← Category.assoc,Cochain.ofHom_comp,Cochain.comp_assoc_of_first_is_zero_cochain,
    inr_fst,Cochain.comp_zero,inr_fst]

theorem total_middle : ((J).comp L rfl).comp (snd a) rfl = ((R).comp B rfl).comp S rfl := by
  rw [total,lift_cochain,pair_π]
  apply (ext_cochain_from_iff V (-1) 0 (by decide)).mpr
  constructor
  · rw [← Cochain.comp_assoc_of_second_is_zero_cochain,front,inl_desc,inl_snd,
      ← Cochain.comp_assoc_of_second_is_zero_cochain,← Cochain.comp_assoc_of_second_is_zero_cochain,
      inl_snd,Cochain.zero_comp,Cochain.zero_comp]
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain,← Cochain.ofHom_comp,front,
    inr_desc,← Category.assoc,Cochain.ofHom_comp,Cochain.comp_assoc_of_first_is_zero_cochain,
    inr_snd,Cochain.comp_id,← Cochain.comp_assoc_of_first_is_zero_cochain,
    ← Cochain.comp_assoc_of_first_is_zero_cochain,inr_snd,Cochain.id_comp,Cochain.ofHom_comp]

theorem total_last : (J).comp (trace U) (zero_add _) = (R).comp (trace b) (zero_add _) := by
  rw [total,lift_cochain,pair_trace,tailPart,descCochain,Cochain.comp_zero,zero_add]

/-- The graded inverse. Its compatibility with the differential follows
from invertibility of the forward chain map in every degree. -/
def inverse : Cochain (obj U) (mappingCone V) 0 :=
  liftCochain V ((L).comp (fst a).1 (zero_add _))
    (ConeRotation.pair b (((L).comp (snd a) rfl).comp S rfl) (trace U)) (zero_add _)

local notation "I" => inverse a b s H h

theorem inverse_fst : (I).comp (fst V).1 (zero_add _) = (L).comp (fst a).1 (zero_add _) :=
  liftCochain_fst ..

theorem inverse_middle : ((I).comp R rfl).comp B rfl = ((L).comp (snd a) rfl).comp S rfl := by
  rw [inverse,liftCochain_snd,pair_π]

theorem inverse_last : ((I).comp R rfl).comp (trace b) (zero_add _) = trace U := by
  rw [inverse,liftCochain_snd,pair_trace]

theorem total_inverse : (J).comp I rfl = Cochain.ofHom (𝟙 _) := by
  apply (ext_cochain_to_iff V 0 1 rfl).mpr
  constructor
  · rw [Cochain.comp_assoc_of_first_is_zero_cochain,inverse_fst,
      ← Cochain.comp_assoc_of_first_is_zero_cochain,total_fst,Cochain.id_comp]
  apply detect b
  · rw [Cochain.comp_assoc_of_first_is_zero_cochain J I,Cochain.comp_assoc_of_first_is_zero_cochain,
      inverse_middle,← Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.comp_assoc_of_first_is_zero_cochain,total_middle,
      Cochain.comp_assoc_of_first_is_zero_cochain,← Cochain.ofHom_comp,hs,
      Cochain.comp_id,Cochain.id_comp]
  rw [Cochain.comp_assoc_of_first_is_zero_cochain J I,Cochain.comp_assoc_of_first_is_zero_cochain,
    inverse_last,total_last,Cochain.id_comp]

theorem inverse_total : (I).comp J rfl = Cochain.ofHom (𝟙 _) := by
  apply detect U
  · apply (ext_cochain_to_iff a 0 1 rfl).mpr
    constructor
    · rw [Cochain.comp_assoc_of_first_is_zero_cochain I J,Cochain.comp_assoc_of_first_is_zero_cochain,
        total_fst,inverse_fst,Cochain.id_comp]
    rw [Cochain.comp_assoc_of_first_is_zero_cochain I J,Cochain.comp_assoc_of_first_is_zero_cochain,
      total_middle,← Cochain.comp_assoc_of_first_is_zero_cochain,
      ← Cochain.comp_assoc_of_first_is_zero_cochain,inverse_middle,
      Cochain.comp_assoc_of_first_is_zero_cochain,← Cochain.ofHom_comp,hs,
      Cochain.comp_id,Cochain.id_comp]
  rw [Cochain.comp_assoc_of_first_is_zero_cochain,total_last,
    ← Cochain.comp_assoc_of_first_is_zero_cochain,inverse_last,Cochain.id_comp]

theorem total_isIso : IsIso (total a b s hs H h) := by
  haveI : ∀ n : ℤ, IsIso ((total a b s hs H h).f n) := by
    intro n
    refine ⟨(I).v n n (add_zero _),?_,?_⟩
    · have e := Cochain.congr_v (total_inverse a b s hs H h) n n (add_zero _)
      rwa [Cochain.comp_v _ _ _ n n n (add_zero _) (add_zero _),
        Cochain.ofHom_v,Cochain.ofHom_v,id_f] at e
    have e := Cochain.congr_v (inverse_total a b s hs H h) n n (add_zero _)
    rwa [Cochain.comp_v _ _ _ n n n (add_zero _) (add_zero _),
      Cochain.ofHom_v,Cochain.ofHom_v,id_f] at e
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Cone of the map into the fiber is the shifted cone of the map out of the cone. -/
def totalIso : mappingCone V ≅ (mappingCone U)⟦(-1 : ℤ)⟧ :=
  letI := total_isIso a b s hs H h
  asIso (total a b s hs H h)

end GLCFoundations.SquareTotal
