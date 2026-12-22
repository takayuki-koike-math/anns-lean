module

public import ANNSUedaBridge.AdicFrameEquiv

/-! # ANNS IV.6.1–4 and IV.6.15. IV.6.3 without convexity, compactness, or fixing the exponent -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable [T2Space X] [SecondCountableTopology X] {J D : DefiningIdeal L.object}
  (hj : J.IsCoherent) (hd : D.IsCoherent) (e : J.support = D.support)

def frameEquiv {I : Type} (P : Transition L I) : P.Completed J ≃ P.Completed D :=
  Transition.Completed.equiv P e
    (Change.Model.finer (example_2_31_i L.manifold) hj hd e)
    (Change.Model.finer (example_2_31_i L.manifold) hd hj e.symm)

include hj hd e in
theorem change_fplb (a : Transition.FPLB J) : Transition.FPLB D := by
  intro I P h F
  rw [← e] at h ⊢
  exact a P h ((frameEquiv hj hd e P).symm F)

include hj hd e in
/-- The change of defining ideal in IV.6.3, for holomorphic atlases. -/
theorem remark_6_3 : Transition.FPLB J ↔ Transition.FPLB D :=
  ⟨change_fplb hj hd e,change_fplb hd hj e.symm⟩

namespace Bundle
variable {W : Opens X} {M N : Sheaf L W}
include hj hd e

theorem trivial_independent : FormallyTrivial M J ↔ FormallyTrivial M D := by
  constructor
  · rintro ⟨b,⟨F⟩⟩
    exact ⟨b,⟨(frameEquiv hj hd e _) F⟩⟩
  · rintro ⟨b,⟨F⟩⟩
    exact ⟨b,⟨(frameEquiv hj hd e _).symm F⟩⟩

theorem iso_independent : FormalIso N M J ↔ FormalIso N M D := by
  constructor
  · rintro ⟨b,c,⟨F⟩⟩
    exact ⟨b,c,⟨(frameEquiv hj hd e _) F⟩⟩
  · rintro ⟨b,c,⟨F⟩⟩
    exact ⟨b,c,⟨(frameEquiv hj hd e _).symm F⟩⟩

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
