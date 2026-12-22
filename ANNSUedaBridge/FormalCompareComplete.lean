module

public import ANNSUedaBridge.FormalCompareScalar

/-! # ANNS IV.6.1–4 and IV.6.15. Criterion for two invertible sheaves on one representative neighborhood -/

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

namespace Bundle
open AlgebraicGeometry Descent
variable {W : Opens X}
variable {M N : Sheaf L W} {S T : Opens W}

variable (b : Framing M) (c : Framing N)
variable {J : DefiningIdeal L.object}

def sectionOfIso (E : N.over S ≅ M.over S) (z : Z ⊆ spread S) :
    ((transition b).difference (transition c)).Section Z where
  V := spread S
  contains := z
  val i := showSec (Scalar.read b c E i)
  hol i _ hv hi := showSec_good _ (Scalar.present b c i hv hi)
  ne i _ hv hi := Scalar.ne b c E i hv hi
  law i j _ hv hi hj := Scalar.law b c E i j hv hi hj

theorem complete_of_iso (v : IsoNear N M J.support) :
    Nonempty (((transition b).difference (transition c)).Completed J) := by
  obtain ⟨S,h,⟨E⟩⟩ := v
  exact ⟨(sectionOfIso b c E h).complete⟩

def FormalIso (N M : Sheaf L W) (J : DefiningIdeal L.object) : Prop :=
  ∃ (b : Framing M) (c : Framing N),
    Nonempty (((transition b).difference (transition c)).Completed J)

theorem iso_of_completion (h : J.support ⊆ (W : Set X)) (t : Transition.FPLB J)
    (v : FormalIso N M J) : IsoNear N M J.support := by
  obtain ⟨b,c,⟨F⟩⟩ := v
  exact comparison_of_trivial b c
    (t _ (Transition.covers_difference (covers b h) (covers c h)) F)

theorem compare_iff (h : J.support ⊆ (W : Set X)) (t : Transition.FPLB J) :
    Nonempty (((transition b).difference (transition c)).Completed J) ↔
      IsoNear N M J.support :=
  ⟨fun v => iso_of_completion h t ⟨b,c,v⟩, complete_of_iso b c⟩

theorem isomorphic_iff (m : Modules.Invertible M) (n : Modules.Invertible N)
    (h : J.support ⊆ (W : Set X)) (t : Transition.FPLB J) :
    FormalIso N M J ↔ IsoNear N M J.support := by
  obtain ⟨b⟩ := Framing.frames_iff.mpr m
  obtain ⟨c⟩ := Framing.frames_iff.mpr n
  exact ⟨iso_of_completion h t, fun v => ⟨b,c,complete_of_iso b c v⟩⟩

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
