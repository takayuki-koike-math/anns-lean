module

public import Oka.AdicPresentation
public import Oka.AdicFibreSystem

/-! Realization of the powers of any finitely generated ideal. The quotient has an intrinsic universal property. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk

variable {l m r : List (Coeff S ⊤)}
variable {I J : Ideal (Coeff S ⊤)} (hI : I.FG)


def generators : List (Coeff S ⊤) := hI.choose.toList

theorem ideal_generators : ideal (generators hI) = I := by
  have h : {x | x ∈ generators hI} = (hI.choose : Set (Coeff S ⊤)) := by
    ext; simp [generators]
  rw [ideal,h]
  exact hI.choose_spec

theorem power_ideal (D : Thickening S B) (n : ℕ) :
    let _ := ring D
    ideal (mixed (generators hI) n) = I ^ n := by
  let _ := ring D
  dsimp only
  exact (generated_mixed (generators hI) n).trans (congrArg (· ^ n) (ideal_generators hI))

def Isolated (D : Thickening S B) (I : Ideal (Coeff S ⊤)) (p : Y) : Prop :=
  ∀ y, (∀ z ∈ I, Parameter.value D z y = 0) → y = p

theorem vanishes_ideal (D : Thickening S B) (p : Y) :
    Vanishes D l p ↔ ∀ z ∈ ideal l, Parameter.value D z p = 0 := by
  let ψ := (B.ev ⟨p,show p ∈ (⊤ : Opens Y) from trivial⟩).comp (D.map ⊤)
  change (∀ z ∈ l, ψ z = 0) ↔ (∀ z ∈ ideal l, ψ z = 0)
  constructor
  · intro h z hz
    have e : ideal l ≤ RingHom.ker ψ := Ideal.span_le.mpr (fun x hx => h x hx)
    exact e hz
  · exact fun h z hz => h z (Ideal.subset_span hz)

theorem isolated_iff (D : Thickening S B) (p : Y) :
    Isolated D I p ↔ Only D (generators hI) p := by
  unfold Only Isolated
  simp only [vanishes_ideal,ideal_generators]

abbrev modulo (M : SheafOfModules.{0} R) (n : ℕ) := Q u M (mixed (generators hI) n)

theorem universal_power (n : ℕ) (a : M ⟶ N) :
    let _ := ring D
    (∀ z ∈ I^n, times T M (pull u.σ ⊤ z) ≫ a = 0) ↔
      ∃! b : modulo u hI M n ⟶ N, out u M (mixed (generators hI) n) ≫ b = a := by
  let _ := ring D
  dsimp only
  rw [← power_ideal hI D n]
  exact universal u _
end Oka.Grauert.Adic
