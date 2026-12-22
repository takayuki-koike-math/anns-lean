module

public import ANNSUedaBridge.IntrinsicJets
public import ANNSUedaBridge.Transfer
public import ANNSUeda.ChapterV.Maximum46

/-! # ANNS V.4.6. The positive and negative families from the intrinsic finite type. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV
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

open Surface
variable [T2Space X]

/-- The same choice of a global function for each exponent gives the sign,
the asymptotic formula and the smooth coefficient equal to one along Z. -/
structure Ends (Z : Set X) (m : ℕ) where
  φ : ℝ → X → ℝ
  factor : ∀ a, SmoothFactor Z a (φ a)
  strict : ∀ a, (m:ℝ) < a → ∃ U : Set X, IsOpen U ∧ Z ⊆ U ∧ Strong (U \ Z) (φ a)
  direction : ∀ b, 0 < b → b < (m:ℝ) →
    ∃ U : Set X, IsOpen U ∧ Z ⊆ U ∧ Negative (U \ Z) (φ b)

theorem both_ends (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z)
    (hf : FiniteType Z m) : Nonempty (Ends Z m) := by
  obtain ⟨J,Ω,A,F,_,⟨R⟩⟩ := intrinsic_jets hs hc hk hf
  let _ := isCompact_iff_compactSpace.mp hc
  obtain ⟨D⟩ := R.ends hf.1
  exact ⟨D.φ,fun a => Family.transfer_factor (D.coefficient a),
    fun a ha => Family.transfer_strong (D.strict a ha),
    fun b hb hl => Family.transfer_negative (D.direction b hb hl)⟩

namespace Ends
variable (D : Ends Z m)

omit [T2Space X] in
include D in
theorem strongEnd {a : ℝ} (ha : (m:ℝ) < a) : StrongEnd Z a := by
  obtain ⟨U,ho,hz,h⟩ := D.strict a ha
  exact ⟨U,D.φ a,ho,hz,h,(D.factor a).transverse ((Nat.cast_nonneg m).trans ha.le)⟩

omit [T2Space X] in
include D in
theorem negativeEnd {b : ℝ} (hb : 0 < b) (hl : b < (m:ℝ)) : NegativeEnd Z b := by
  obtain ⟨U,ho,hz,h⟩ := D.direction b hb hl
  exact ⟨U,D.φ b,ho,hz,h,(D.factor b).transverse hb.le⟩

end Ends

end
end ANNS.ChapterV
