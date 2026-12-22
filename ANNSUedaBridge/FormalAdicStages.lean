module

public import ANNSUedaBridge.FormalAdicInner
public import ANNS.ChapterIII.IdentityCharts

/-! # ANNS IV.2.18. The natural isomorphism of finite systems and complex-space structure on every intrinsic stage -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

variable (h : IsComplexSpace R) (hj : J.IsCoherent)
include h hj

theorem inner_complex (n : ℕ) : IsComplexSpace (Intrinsic.stage (object J) n) := by
  let e := innerIso h hj n
  let _ := Modification.iso_open e
  exact Resolution.IdentityGluing.space_out e.hom (jet_complex h (reduced_coherent h hj) n)

/-- Compatibility of the stage isomorphisms with all transition maps. -/
theorem innerIso_natural (d : m ≤ n) :
    JetStage.inclusion (Intrinsic.ideal (object J)) d ≫ (innerIso h hj n).hom =
      (innerIso h hj m).hom ≫ JetStage.inclusion (reducedIdeal J) d := by
  apply (cancel_mono (thick (reducedIdeal J) n).inclusionMap).mp
  rw [Category.assoc, innerIso_over, Category.assoc, inclusion_over, innerIso_over]
  unfold innerMap inner
  rw [← Category.assoc,inclusion_over]

def stageIso : spaces (Intrinsic.ideal (object J)) ≅ spaces (reducedIdeal J) :=
  NatIso.ofComponents (innerIso h hj) (fun i => innerIso_natural h hj i.le)

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
