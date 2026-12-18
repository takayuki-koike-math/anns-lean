module

public import Oka.FormalFibreExact
public import Oka.FormalFibreExtension
public import Oka.KilledTransition

/-! The obstruction to extension transforms by multiplication by the parameter gap. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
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
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)
variable (h : Regular u M z)


omit [T2Space X] [T1Space Y] in
theorem stalkBoundary_val (n : ℕ) (x : G c (Parameter.image u (fibre u M (z^n)) q) p) :
    (stalkBoundary u M z q c p h n x).val =
      morph c p (connecting u M (z^n) q (regular_power u M z h n)) x := by
  rw [stalkBoundary,LinearMap.comp_apply,LinearEquiv.coe_coe,kernelEquiv_val,
    ← ComplexStalk.comp,obstruction,ExactPair.lift_ι]

theorem obstruction_val (n : ℕ) (x : G c (Parameter.image u (fibre u M (z^n)) q) p) :
    (obstructionAt u M z q c p a hp h n (atLevel u M z q c p a hp n x)).val =
      morph c p (connecting u M (z^n) q (regular_power u M z h n)) x := by
  rw [obstructionAt,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    stalkBoundary_val]

theorem obstruction_natural (k n : ℕ) (x : level u M z q c p (k+n)) :
    obstructionAt u M z q c p a hp h n (restrictions u M z q c p k n x) =
      lowerKilled D c (Parameter.image u M (q+1)) p z k n
        (obstructionAt u M z q c p a hp h (k+n) x) := by
  obtain ⟨x,rfl⟩ := (atLevel u M z q c p a hp (k+n)).surjective x
  apply Subtype.ext
  rw [compatible_level,lower_val,obstruction_val,obstruction_val,images,← ComplexStalk.comp,
    transition_connecting u _ q (regular_power u M z h (k+n)),ComplexStalk.comp]

include h in
theorem range_stops {k : ℕ} (hs : Principal.Stops D c (Parameter.image u M (q+1)) p z k)
    (n : ℕ) : (restrictions u M z q c p k n).range = (change u M z q c p a hp n).range := by
  apply le_antisymm _ ((range_le u M z q c p a hp n).trans (extendable_le u M z q c p k n))
  rintro _ ⟨x,rfl⟩
  apply ((exact_level u M z q c p a hp h n).exact _).mp
  rw [obstruction_natural,lower_zero D c _ p z k n hs]
  rfl

end Oka.Grauert.FormalFibre
