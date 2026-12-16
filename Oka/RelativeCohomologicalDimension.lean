module

public import Oka.CompactDimensionZero
public import Oka.FibreAnalytic

/-! The sharp relative cohomological dimension at a point is computed on the compact reduced support lying over it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologicalDimension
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
open Reduction


def relative : ℕ := cd a (Z := moduleSupport M ∩ Fiber f p) (hf.compact isCompact_singleton)

include a b hf

theorem relative_le :
    relative M p a hf ≤ q ↔ AtMost u q p (moduleSupport M) :=
  (le_iff a (Z := moduleSupport M ∩ Fiber f p) (hf.compact isCompact_singleton) q).trans
    (intrinsic u M q p a b hf).symm

theorem relative_bound : AtMost u (relative M p a hf) p (moduleSupport M) :=
  (relative_le u M _ p a b hf).mp le_rfl

theorem vanishes (h : relative M p a hf < q) (hs : moduleSupport N ⊆ moduleSupport M)
    (hN : Coherent R N) : p ∉ moduleSupport (Parameter.image u N q) :=
  relative_bound u M p a b hf q h N hs hN

omit [SecondCountableTopology Y] in
theorem sharp (hne : (moduleSupport M ∩ Fiber f p).Nonempty) :
    ∃ L : SheafOfModules.{0} A.R, moduleSupport L ⊆ moduleSupport M ∩ Fiber f p ∧
      Coherent A.R L ∧ Coherent R ((Layers.forget T).obj L) ∧
      p ∈ moduleSupport (Parameter.image u ((Layers.forget T).obj L) (relative M p a hf)) := by
  obtain ⟨L,hL,hc,e⟩ := attained a (hf.compact isCompact_singleton) hne
  refine ⟨L,hL,hc,Layers.restriction T hc,?_⟩
  have h : Serre.OverPoint f p L := fun _ hx => (hL hx).2
  apply (on_support u L _ b hc a (hf.mono (hL.trans inter_subset_left)) p).mpr
  by_contra hv
  exact e ((off_iff g.ringMap L _ p h).mp hv)

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem relative_zero (g : Map A B f) (T : Thickening R A) (hM : Coherent R M) :
    relative M p a hf = 0 ↔ (moduleSupport M ∩ Fiber f p).Finite :=
  zero_iff a _ (analytic_fibre_support g T a b hM p)

end Oka.Grauert.CohomologicalDimension
