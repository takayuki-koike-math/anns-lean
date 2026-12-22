module

public import ANNSUedaBridge.FormalIVChartSigns

/-! # ANNS IV.2.14. Uniform propagation in a complex space via an ambient analytic chart -/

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

open ComplexTangent Along Branches
variable {A B : Set R.space}

theorem propagate_chart (P : QuotientPatch R x) (c : IsClosed K)
    (k : SignsAt (drawn P K) P.center.val.val) (g : SignsAt (drawn P A) P.center.val.val) :
    Propagates K A x := by
  have i := P.immersion.base_open
  have j : IsClosedEmbedding P.ideal.j := P.ideal.closed.isClosedEmbedding_subtypeVal
  have t : Propagates K A (P.i.val.base P.center) := by
    apply Propagates.of_open i
    apply Propagates.of_image j.isEmbedding
    apply Propagates.open_image P.domain.isOpen.isOpenEmbedding_subtypeVal
      (j.isClosedMap _ (c.preimage i.continuous))
    exact fun _ f e => k.propagates g f e
  rwa [P.atCenter] at t

theorem SemianalyticAt.propagates (k : SemianalyticAt R K x) (c : IsClosed K)
    (a : Analytic R x (setGerm R x A)) (b : Analytic R x (setGerm R x B)) :
    Propagates K (A \ B) x := by
  obtain ⟨P,p⟩ := k
  apply propagate_chart P c p
  rw [drawn_diff]
  exact (drawn_analytic P a).diff (drawn_analytic P b)

end Frisch

end ANNS.ChapterIV.SteinLimit
