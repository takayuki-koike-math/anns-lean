module

public import ANNSUedaBridge.FlatConverse

/-! # ANNS IV.3.5–9. Subtracting an actual global flat section in resonant degrees -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace Best.Flat
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open UedaEstimate UedaEstimate.Cech
open ComplexGeometry Sharp
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable {a : Edges U Torus} {f : I → X → ℂ} {g : I → I → X → ℂ} {n : ℕ}
variable (B : Atlas X)
variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a)
local notation "c₀" => classOf hu a ha
local notation "d₀" => Overlap.distanceSequence B c₀
variable [Finite I] (t : Good U)

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [Finite I] in
theorem center_at (h : error a n = 0) (hf : Hol B U f) (he : Overlap.equationAt a n g f)
    (i : I) (x : X) :
    ∃ b, Hol B U b ∧ Overlap.equationAt a n g b ∧ b i x = 0 := by
  let r := (unit a n i)⁻¹ * f i x
  refine ⟨fun j y => f j y - unit a n j * r,fun j y u => (hf j y u).sub analyticAt_const,?_,?_⟩
  · intro j k y hj hk
    have u := unit_bound a n j k y hj hk
    rw [twist,transition_power,h] at u
    have z := sub_eq_zero.mp (norm_le_zero_iff.mp u)
    rw [← he j k y hj hk, mul_sub,← mul_assoc _ (unit a n k),z]
    ring
  · have w : unit a n i ≠ 0 := norm_ne_zero_iff.mp ((norm_unit a n i).trans_ne one_ne_zero)
    exact sub_eq_zero.mpr (mul_inv_cancel_left₀ w (f i x)).symm

include hu ha t

theorem resonant :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,d₀ n = 0 → (problem B a n).Bound K := by
  have p : ∀ x,∃ i,x ∈ U i := fun x => Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu];trivial)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi⟩ := p x
  obtain ⟨K,k,b⟩ := anchored B p
  obtain ⟨L,_,y⟩ := upper_comparison hu ha B t
  refine ⟨K,k,?_⟩
  rintro n r g ⟨hg,f,hf,he⟩
  have e : error a n = 0 := (y n |>.trans_eq (by rw [r,mul_zero])).antisymm (error_nonneg a n)
  obtain ⟨s,v,w,u⟩ := center_at B e hf he i x
  have m : 0 ≤ edgeNorm U g := norm_nonneg' hg
  have j := b _ s _ (unitary _) v m (residual w hg) ⟨i,x,hi,u⟩
  have d := mul_nonneg k.le m
  exact ⟨s,⟨bounded_sizes d j,v,w⟩,sup_le_bound d j⟩

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
