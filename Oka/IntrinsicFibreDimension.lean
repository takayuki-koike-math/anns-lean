module

public import Oka.FibreZeroComparison
public import Oka.ReductionDimension

/-! Relative cohomological dimension depends only on the compact reduced support of the fibre, with no choice of scalars or equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Reduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}

open Layers Locality
variable (M) (q : ℕ) (p : Y)
open Adic Remmert
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) {Z : Set X}
variable [SecondCountableTopology Y]


def AmbientBound (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (q : ℕ) (Z : Set X) : Prop :=
  ∀ i > q, ∀ L : SheafOfModules.{0} R, moduleSupport L ⊆ Z → Coherent R L →
    Subsingleton ((under L).H i)

def FibreBound (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (f : TopCat.of X ⟶ TopCat.of Y)
    (p : Y) (q : ℕ) (Z : Set X) : Prop :=
  ∀ i > q, ∀ L : SheafOfModules.{0} R, moduleSupport L ⊆ Z → Coherent R L →
    Subsingleton ((OnFibre.restrict f p L).H i)

section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [LocallyCompactSpace Y]
    [SecondCountableTopology Y]

theorem carried (h : Z ⊆ Fiber f p) :
    AtMost u q p Z ↔ AmbientBound R q Z := by
  refine ⟨fun e i hi L hv hL => ?_,fun e i hi L hv hL => ?_⟩
  · exact (off_iff u.σ L i p (fun _ hx => h (hv hx))).mp (e i hi L hv hL)
  · exact (off_iff u.σ L i p (fun _ hx => h (hv hx))).mpr (e i hi L hv hL)

theorem carried_fibre [T2Space X] (h : Z ⊆ Fiber f p) :
    AtMost u q p Z ↔ FibreBound R f p q Z := by
  refine ⟨fun e i hi L hv hL => ?_,fun e i hi L hv hL => ?_⟩
  · exact (fibre_off_iff u.σ L i p (fun _ hx => h (hv hx))).mp (e i hi L hv hL)
  · exact (fibre_off_iff u.σ L i p (fun _ hx => h (hv hx))).mpr (e i hi L hv hL)
end

include a b hf

theorem ambient_iff : AtMost u q p (moduleSupport M) ↔
    AmbientBound R q (moduleSupport M ∩ Fiber f p) :=
  (on_fibre u M q p a b hf).trans (carried u q p inter_subset_right)

theorem fibre_iff : AtMost u q p (moduleSupport M) ↔
    FibreBound R f p q (moduleSupport M ∩ Fiber f p) :=
  (on_fibre u M q p a b hf).trans (carried_fibre u q p inter_subset_right)

theorem intrinsic : AtMost u q p (moduleSupport M) ↔
    AmbientBound A.R q (moduleSupport M ∩ Fiber f p) :=
  (on_fibre u M q p a b hf).trans ((dimension_iff u M q p a b hf inter_subset_left).trans
    (carried (liftReduced g) q p inter_subset_right))

theorem reduced_fibre : AtMost u q p (moduleSupport M) ↔
    FibreBound A.R f p q (moduleSupport M ∩ Fiber f p) :=
  (on_fibre u M q p a b hf).trans ((dimension_iff u M q p a b hf inter_subset_left).trans
    (carried_fibre (liftReduced g) q p inter_subset_right))

end Oka.Grauert.Reduction
