module

public import Oka.ReductionInduction
public import Oka.LocalDimension
public import Oka.RemmertSupport

/-! The relative cohomological dimension on a proper support is invariant under nilpotent thickenings of both source and target. -/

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


include a b hf

theorem dimension_iff (hz : Z ⊆ moduleSupport M) :
    AtMost u q p Z ↔ AtMost (liftReduced g) q p Z := by
  constructor
  · intro h i hi L hs hL
    have e := on_support u L i b hL a (hf.mono (hs.trans hz)) p
    have hv : moduleSupport ((Layers.forget T).obj L) ⊆ Z := hs
    exact fun x => h i hi _ hv (Layers.restriction T hL) (e.mpr x)
  · intro h i hi N hs hN
    apply vanishes u N i p (hf.mono (hs.trans hz)) a b hN
    intro k
    exact h i hi _ ((graded_le (T.layer N k) T).trans ((layer_le N T k).trans hs))
      (T.graded_coherent (T.layer_coherent hN k))

variable [SecondCountableTopology Y]

theorem on_fibre :
    AtMost u q p (moduleSupport M) ↔ AtMost u q p (moduleSupport M ∩ Fiber f p) := by
  let Q := QuotientSheaf A (moduleSupport M)
  have e : moduleSupport Q = moduleSupport M :=
    (quotient_support A (moduleSupport M)).trans (support_closed M).closure_eq
  have h := LocalAdic.on_support (liftReduced g) Q q b.scalars p a b (hf.mono e.le)
  rw [e] at h
  exact (dimension_iff u M q p a b hf (Subset.refl _)).trans
    (h.trans (dimension_iff u M q p a b hf inter_subset_left).symm)

theorem same_fibre (hN : ProperSupport f N)
    (e : moduleSupport M ∩ Fiber f p = moduleSupport N ∩ Fiber f p) :
    AtMost u q p (moduleSupport M) ↔ AtMost u q p (moduleSupport N) := by
  rw [on_fibre u M q p a b hf,on_fibre u N q p a b hN,e]

end Oka.Grauert.Reduction
