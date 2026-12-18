module

public import Oka.AdicTopChange
public import Oka.AdicNakayama
public import Oka.GrauertProperSupport
public import Oka.StalkBaseChange

/-! A finite sequence is regular here if each pulled-back parameter acts injectively on the module cut down by its predecessors. No condition is imposed on the final quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

def RegularOn (M : SheafOfModules.{0} R) : List (Coeff S ⊤) → Prop
  | [] => True
  | z :: l => Regular u M z ∧ RegularOn (fibre u M z) l

def Stagewise (M : SheafOfModules.{0} R) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y) :
    List (Coeff S ⊤) → Prop
  | [] => True
  | z :: l => Function.Injective (scale D c (Parameter.image u M q) p z) ∧
      Stagewise (fibre u M z) q c p l

theorem regular_cons :
    RegularOn u M (z :: l) ↔ Regular u M z ∧ RegularOn u (fibre u M z) l := Iff.rfl

theorem stagewise_cons :
    Stagewise u M q c p (z :: l) ↔ Function.Injective (scale D c (Parameter.image u M q) p z) ∧
      Stagewise u (fibre u M z) q c p l := Iff.rfl

theorem onto_iff (l : List (Coeff S ⊤)) :
    Function.Surjective (compare u M q c p l) ↔ Function.Surjective (toCut u q c p M l) := by
  rw [← LinearMap.range_eq_top,← LinearMap.range_eq_top,compare_range]

theorem principal_kernel (h : Regular u M z) (x : E u q c p M) :
    pushMap u q c p (proj u M z) x = 0 ↔
      ∃ y, scale D c (Parameter.image u M q) p z y = x :=
  ComplexStalk.exact c p (left_exact u M z q h).exact x

theorem principal_onto (h : Regular u M z) :
    Function.Surjective (pushMap u q c p (proj u M z)) ↔
      Function.Injective (scale D c (Parameter.image u M (q+1)) p z) := by
  have l := ComplexStalk.exact c p (middle_exact u M z q h).exact
  have r := ComplexStalk.exact c p (right_exact u M z q h).exact
  rw [injective_iff_map_eq_zero]
  constructor
  · intro e x hx
    obtain ⟨y,rfl⟩ := (r x).mp hx
    exact (l y).mpr (e y)
  · intro e y
    exact (l y).mp (e _ ((r _).mpr ⟨y,rfl⟩))
end Oka.Grauert.RegularSequence
