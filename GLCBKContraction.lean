import GLCBKPrism

/-! # A strong deformation retraction of the Bousfield–Kan end -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {k : Type u} [Field k] (T X : CochainComplex (ModuleCat.{u} k) ℤ)
variable {m n t : SimplexCategoryᵒᵖ}

theorem get_ext {x y : (total T X).obj n}
    (h : ∀ j, get T X x j = get T X y j) : x = y :=
  read_ext T X (P := domain (Idx X) n) h

def move (x : (total T X).obj n) (τ : time.{u} n) : (total T X).obj n :=
  pack T X (P := domain (Idx X) n) (fun j => prism {j} τ ≫ get T X x j)

theorem get_move (x : (total T X).obj n) (τ : time.{u} n) (j : vectors X) :
    get T X (move T X x τ) j = prism {j} τ ≫ get T X x j :=
  read_pack T X (P := domain (Idx X) n) (fun i => prism {i} τ ≫ get T X x i) j

def cylinder : total T X ⊗ Δ[1] ⟶ total T X where
  app _ p := move T X p.1 p.2
  naturality := by
    intro n m θ
    funext p
    apply get_ext T X
    intro j
    change get T X (move T X ((total T X).map θ p.1) ((Δ[1] : SSet.{u}).map θ p.2)) j =
      get T X ((total T X).map θ (move T X p.1 p.2)) j
    rw [get_move,get_map,get_map,get_move,← assoc,prism_natural,assoc]

theorem cylinder_zero : endpoint (total T X) 0 ≫ cylinder T X = 𝟙 _ := by
  apply NatTrans.ext
  funext n x
  apply get_ext T X
  intro j
  change get T X (move T X x (SSet.stdSimplex.const 1 0 n)) j = get T X x j
  rw [get_move,prism_start,id_comp]

theorem cylinder_one : endpoint (total T X) 1 ≫ cylinder T X = back T X ≫ forward T X := by
  apply NatTrans.ext
  funext n x
  apply get_ext T X
  intro j
  change get T X (move T X x (SSet.stdSimplex.const 1 1 n)) j =
    get T X ((forward T X).app n ((back T X).app n x)) j
  rw [get_move,prism_end,get_forward]
  apply NatTrans.ext
  funext t p
  change (coord T X j).map p.2.down.op (value T X x j) =
    (proj T X j).app t ((whole T X).map p.2.down.op ((back T X).app n x))
  rw [FunctorToTypes.naturality,back_proj]

theorem relative (x : (whole T X).obj n) (τ : time.{u} n) :
    move T X ((forward T X).app n x) τ = (forward T X).app n x := by
  apply get_ext T X
  intro j
  rw [get_move,get_forward,← assoc,prism_snd]

theorem over (x : (total T X).obj n) (τ : time.{u} n) :
    (back T X).app n (move T X x τ) = (back T X).app n x := by
  apply proj_ext T X
  intro j
  rw [back_proj,back_proj,value,value,get_move]
  exact congrArg ((get T X x j).app n) (prism_tip {j} τ)

theorem deformation :
    forward T X ≫ back T X = 𝟙 _ ∧
    endpoint (total T X) 0 ≫ cylinder T X = 𝟙 _ ∧
    endpoint (total T X) 1 ≫ cylinder T X = back T X ≫ forward T X ∧
    (forward T X ▷ (Δ[1] : SSet.{u})) ≫ cylinder T X =
      EndpointPath.hold (whole T X) ≫ forward T X ∧
    cylinder T X ≫ back T X = EndpointPath.hold (total T X) ≫ back T X :=
  ⟨forward_back T X,cylinder_zero T X,cylinder_one T X,
    NatTrans.ext (funext fun _ => funext fun p => relative T X p.1 p.2),
    NatTrans.ext (funext fun _ => funext fun p => over T X p.1 p.2)⟩

end GLCFoundations.FieldStages.BK
