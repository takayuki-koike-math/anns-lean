module

public import ANNSUedaBridge.TubeChoice
public import ANNSUedaBridge.SteinIndependence

/-! # ANNS IV.1.38. Fixed-index cofinal Stein covers as in (276). -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

namespace Shrinking

/-- The fixed finite index and cofinal shrinking property of (276).
All finite nonempty intersections are Stein. -/
structure SteinSequence (C : Set X) where
  size : ℕ
  patch : ℕ → Fin size → Opens X
  small : ∀ n i,SecondCountableTopology (patch n i)
  covers : ∀ n,∀ x ∈ C,∃ i,x ∈ patch n i
  compact : ∀ n i,IsCompact (closure (patch n i : Set X))
  shrink : ∀ n i,closure (patch (n+1) i : Set X) ⊆ patch n i
  cofinal : ∀ W : Opens X,C ⊆ W → ∀ᶠ n in atTop,∀ i,patch n i ≤ W
  intersection : ∀ n (t : Finset (Fin size)), t.Nonempty → Panels.Stein (⨅ i : t,patch n i.val)

namespace SteinSequence
variable (S : SteinSequence C)

def panels (n : ℕ) : Panels C :=
  ⟨S.size,S.patch n,S.small n,S.covers n⟩

theorem stein (n : ℕ) (i : Fin S.size) : Panels.Stein (S.patch n i) := by
  let t : Finset (Fin S.size) := {i}
  have h : (⨅ j : t,S.patch n j.val) = S.patch n i := by
    apply le_antisymm (iInf_le _ (⟨i,Finset.mem_singleton_self i⟩ : t))
    apply le_iInf
    intro j
    rw [Finset.mem_singleton.mp j.property]
  rw [← h]
  exact S.intersection n t (Finset.singleton_nonempty i)

theorem steinCofinal : Families.SteinCofinal S.panels := by
  intro W h
  obtain ⟨n,hn⟩ := (S.cofinal W h).exists
  exact ⟨n,fun i => ⟨hn i,S.stein n i⟩⟩

theorem topology [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    Families.topology S.panels = Families.natural C :=
  Families.topology_stein S.panels hr hc S.steinCofinal

end SteinSequence
end Shrinking

end
end ANNS.ChapterIV.JetTopology
