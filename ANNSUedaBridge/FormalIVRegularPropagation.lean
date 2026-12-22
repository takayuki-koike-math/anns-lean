module

public import ANNSUedaBridge.FormalIVPropagatesPull
public import ANNSUedaBridge.FormalIVChartPropagation
public import ANNSUedaBridge.FormalIVVanishingUniform
public import ANNS.ChapterIII.SingularLocus
public import ANNS.ChapterIII.ClosedComplexSpace

/-! # ANNS IV.2.14. The regular part in a smaller analytic chart -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open Along Branches Reduction SmoothLocus
variable {A B : Set R.space} {f : Family R}

theorem singular_analytic (h : IsComplexSpace R) (a : AnalyticSubset R A) :
    AnalyticSubset R (singularPart R A) := by
  have f := (theorem_2_163 h a).1
  have q := (vanishing R A).closed_space h f
  exact IdealComparison.image_analytic _ _ f (theorem_2_52 q).2.1

theorem regular_diff (a : AnalyticSubset R A) :
    regularPart R A = A \ singularPart R A := by
  rw [parts a]
  ext y
  constructor
  · exact fun u => ⟨regularPart_sub a u,fun l => l.2 u⟩
  · exact fun l => of_not_not fun u => l.2 ⟨l.1,u⟩

variable {T : LocRingSpC} (j : R ⟶ T) [o : LocallyRingedSpace.IsOpenImmersion j.val]

theorem image_germ (a : AnalyticSubset R A) (x : R.space) :
    Analytic T (j.val.base x) (setGerm T (j.val.base x) (j.val.base '' A)) := by
  apply SingularLocus.open_test j
  have e : Injective j.val.base := o.base_open.injective
  rw [preimage_image_eq _ e]
  exact analytic_germ a x

theorem on_regular {L : Set T.space} (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (k : SemianalyticAt T L (j.val.base x)) (c : IsClosed L) :
    Propagates (j.val.base ⁻¹' L) (regularPart R A) x := by
  apply Propagates.pull (j := j.val.base) o.base_open
  have e : Injective j.val.base := o.base_open.injective
  rw [regular_diff a,image_sdiff e]
  exact k.propagates c (image_germ j a x) (image_germ j (singular_analytic h a) x)

end Frisch

end ANNS.ChapterIV.SteinLimit
