module

public import ANNSUedaBridge.AdicFrameTransfer

/-! # ANNS IV.6.1–4 and IV.6.15. Change of ideal for a compatible family of formal frames -/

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

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open Change Change.Tower
namespace Completed
variable {D : DefiningIdeal L.object} (a : P.Completed J)

variable (e : J.support = D.support) (q : Change.Model.Finer J D)

def transferFrame (n : ℕ) : Frame P D n where
  val := a.transferUnit e q n
  lift i x hx hi := by
    obtain ⟨m,k⟩ := Change.Model.power q x n
    obtain ⟨U,f,b,d,h,t⟩ := (a.frame m).lift i x (e.ge hx) hi
    have r : ∀ᶠ y in 𝓝 x,(J.atPoint y)^(m+1) ≤ (D.atPoint y)^(n+1) := k
    obtain ⟨G,l,o,u⟩ := mem_nhds_iff.mp (r.and (U.isOpen.mem_nhds b))
    let V : Opens X := ⟨G,o⟩
    have v : V ≤ U := fun _ w => (l w).2
    refine ⟨V,f,u,v.trans d,fun _ w => h _ (v w),?_⟩
    intro y hy w
    have j := (l w).1
    rw [a.transfer_formula e q i hy _ j]
    exact congrArg (Tower.factor j) (t y (e.ge hy) (v w))
  glues i j _ hx hi hj := a.transfer_glue e q i j hx hi hj

def transfer : P.Completed D where
  frame := a.transferFrame e q
  compatible _ _ h i x hx hi :=
    Tower.compat (Tower.changeRing (Change.Model.refines q x) (a.entries i x (e.ge hx) hi)) h

end Completed
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
