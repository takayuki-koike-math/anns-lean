module

public import ANNSUedaBridge.FormalLogResidual
public import ANNSUedaBridge.FormalSectionPull
public import ANNSUedaBridge.FormalSupport

/-! # ANNS IV.6.15, arbitrary dimension. An open cover of the Rossi level adapted to the chosen order -/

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

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
variable {F : Completed P J} {S : Normalization (F.frame 0) K} {W : Opens X}

/-- The parameter n is fixed *after* choosing W. No common neighborhood of
analytic representatives at all orders is needed. -/
structure Window (S : Normalization (F.frame 0) K) (n : ℕ) (W : Opens X) where
  B : Opens W
  idx : K
  sub : ∀ y : W,y ∈ B → y.val ∈ (S.rep idx).V
  c : X → ℂ
  hol : ∀ y : W,y ∈ B → L.Good c y.val
  center : ∀ y : W,y ∈ B → y.val ∈ J.support →
    ∃ u : Correction (S.rep idx) n, y.val ∈ u.high.V ∧ c = u.log

namespace Window

def inside (S : Normalization (F.frame 0) K) (i : K)
    (u : Correction (S.rep i) n) (W : Opens X) : Window S n W where
  B := ⟨Subtype.val ⁻¹' u.high.V,u.high.V.isOpen.preimage continuous_subtypeVal⟩
  idx := i
  sub _ h := u.sub h
  c := u.log
  hol _ h := u.regular h
  center _ h _ := ⟨u,h,rfl⟩

def exterior (S : Normalization (F.frame 0) K) (i : K)
    (n : ℕ) (W : Opens X) : Window S n W where
  B := ⟨Subtype.val ⁻¹' (((S.rep i).V : Set X) ∩ (J.support : Set X)ᶜ),
    ((S.rep i).V.isOpen.inter J.closed.isOpen_compl).preimage continuous_subtypeVal⟩
  idx := i
  sub _ h := h.1
  c := 0
  hol _ _ := analyticAt_const
  center _ h k := (h.2 k).elim

theorem total (w : W ≤ S.region) (n : ℕ) : iSup (B : Window S n W → Opens W) = ⊤ := by
  refine top_unique fun y _ => Opens.mem_iSup.mpr ?_
  obtain ⟨i,h⟩ := Opens.mem_iSup.mp (w y.property)
  by_cases k : y.val ∈ J.support
  · obtain ⟨u,v⟩ := correct (S.rep i) n k h
    exact ⟨inside S i u W,v⟩
  exact ⟨exterior S i n W,h,k⟩

end Window
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
