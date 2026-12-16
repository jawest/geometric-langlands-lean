import GLCFiberRotationChain

/-! # The two maps defined by one signed homotopy -/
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

def lift (b : W ⟶ Y) [HasHomotopyCofiber b] (w : X ⟶ W) (H : Cochain X Y (-1))
    (h : δ (-1) 0 H = Cochain.ofHom (w ≫ b)) : X ⟶ obj b :=
  Cocycle.homOf ((mappingCone.liftCocycle b (Cocycle.ofHom w) (-H)
    (neg_add_cancel 1) (by
      change δ _ _ _ + (Cochain.ofHom w).comp _ _ = 0
      rw [δ_neg,h,Cochain.ofHom_comp,neg_add_cancel])).rightShift (-1) 0 rfl)

theorem lift_cochain (b : W ⟶ Y) [HasHomotopyCofiber b] (w : X ⟶ W) (H : Cochain X Y (-1))
    (h : δ (-1) 0 H = Cochain.ofHom (w ≫ b)) :
    Cochain.ofHom (lift b w H h) = pair b (Cochain.ofHom w) H := by
  rw [lift,Cocycle.cochain_ofHom_homOf_eq_coe]
  rfl

variable (a : X ⟶ W) (b : W ⟶ Y) (s : W ⟶ W) (hs : s ≫ s = 𝟙 W)
  (H : Cochain X Y (-1)) (h : δ (-1) 0 H = Cochain.ofHom (a ≫ s ≫ b))
  [HasHomotopyCofiber a] [HasHomotopyCofiber b]
def outMap : mappingCone a ⟶ Y := mappingCone.desc a H (s ≫ b) h
def inMap : X ⟶ obj b := lift b (a ≫ s) H (by rw [Category.assoc,h])

local notation "U" => outMap a b s H h
local notation "V" => inMap a b s H h

omit [HasHomotopyCofiber b] in
theorem out_inr : mappingCone.inr a ≫ U = s ≫ b := mappingCone.inr_desc _ _ _ _
omit [HasHomotopyCofiber b] in
theorem out_inl :
    (mappingCone.inl a).comp (Cochain.ofHom U) (add_zero _) = H := mappingCone.inl_desc _ _ _ _

omit [HasHomotopyCofiber a] in
theorem in_π : V ≫ π b = a ≫ s := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp,inMap,lift_cochain,pair_π]

omit [HasHomotopyCofiber a] in
theorem in_trace : (Cochain.ofHom V).comp (trace b) (zero_add _) = H := by
  rw [inMap,lift_cochain]
  exact pair_trace _ _ _

variable [HasHomotopyCofiber (inMap a b s H h)]


/-- Projection from the total cone to the first cone. -/
def front : mappingCone V ⟶ mappingCone a :=
  mappingCone.desc V (mappingCone.inl a) (π b ≫ s ≫ mappingCone.inr a) (by
    rw [mappingCone.δ_inl,← Category.assoc,in_π,Category.assoc,← Category.assoc s,hs,Category.id_comp])

def tailPart : Cochain (mappingCone V) Y (-1) :=
  mappingCone.descCochain V (0 : Cochain X Y (-2)) (trace b) (by decide)

theorem back_d : δ (-1) 0 (tailPart a b s H h) = Cochain.ofHom (front a b s hs H h ≫ U) := by
  rw [tailPart,mappingCone.δ_descCochain _ _ _ _ _ (by decide),δ_zero,zero_add,
    Int.negOnePow_zero,one_smul,in_trace,trace_d,Cochain.ofHom_comp]
  apply (mappingCone.ext_cochain_from_iff V (-1) 0 (by decide)).mpr
  constructor
  · rw [Cochain.comp_add,← Cochain.comp_assoc _ _ _ (neg_add_cancel 1) (by decide) (by decide),
      mappingCone.inl_fst,Cochain.id_comp,← Cochain.comp_assoc_of_second_is_zero_cochain,
      mappingCone.inl_snd,Cochain.zero_comp,add_zero,
      Cochain.ofHom_comp,← Cochain.comp_assoc_of_second_is_zero_cochain,front,mappingCone.inl_desc,out_inl]
  rw [Cochain.comp_add,← Cochain.comp_assoc_of_first_is_zero_cochain,mappingCone.inr_fst,
    Cochain.zero_comp,zero_add,← Cochain.comp_assoc_of_first_is_zero_cochain,mappingCone.inr_snd,
    Cochain.id_comp,← Cochain.ofHom_comp,← Cochain.ofHom_comp,← Category.assoc,front,
    mappingCone.inr_desc,Category.assoc,Category.assoc,out_inr,← Category.assoc s,hs,Category.id_comp]

def total [HasHomotopyCofiber U] : mappingCone V ⟶ obj U := lift U (front a b s hs H h) (tailPart a b s H h) (back_d a b s hs H h)

end GLCFoundations.SquareTotal
