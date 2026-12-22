module

public import ANNSUedaBridge.Obstruction
public import ANNS.ChapterIII.PoleCurveMetric

/-! # ANNS V.4.6. Polar jets including their global correction and finite critical set, starting at finite type. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open NormalJet UedaLevi
variable [T2Space X]

theorem Family.jets (F : Family A) (hc : IsCompact Z) (hk : IsConnected Z)
    (hm : 0 < m) (ha : A.Order m) (hn : ¬ HasOrder Z (m+1)) :
    Nonempty (PolarJets (F.submanifold hc.isClosed) F.patches m) := by
  let _ := isCompact_iff_compactSpace.mp hc
  let _ := isConnected_iff_connectedSpace.mp hk
  exact curve_jets (F.submanifold hc.isClosed) hm F.flat (F.order ha) (F.obstructed hn)

/-- Polar jets for V.4.6 in a compact connected smooth curve of finite type.
No covering, choice of Kähler metric, solution to a cocycle problem or
description of the exceptional points is required. -/
theorem intrinsic_jets (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z)
    (hf : FiniteType Z m) :
    ∃ (J : Type) (Ω : Set X) (A : System Z J Ω) (F : Family A),
      A.Order m ∧ Nonempty (PolarJets (F.submanifold hc.isClosed) F.patches m) := by
  obtain ⟨J,Ω,A,ha⟩ := hf.2.1
  obtain ⟨F⟩ := Family.exists_family hs A
  exact ⟨J,Ω,A,F,ha,F.jets hc hk hf.1 ha hf.2.2⟩

end
end ANNS.ChapterV.Surface
