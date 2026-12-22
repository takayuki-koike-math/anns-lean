module

public import ANNS.ChapterIII.TowerIdentityStep

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Extend
variable {b : M ⟶ R} [LocallyRingedSpace.IsOpenImmersion b.val]
  (hw : AnalyticSubset R W) (hd : Dense Wᶜ)
  (hs : W ⊆ range i.val.base) (hb : range b.val.base = Wᶜ)
  (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)

variable (u : Tower ρ (i.val.base ⁻¹' W)) (D : Patch i b ρ)
  (P : ∀ n, Patch i b (u.initial n)) (h : IsComplexSpace R) (hr : Reduced R)

include hb in
theorem exists_patch (a : Over ρ (i.val.base ⁻¹' W)) : Nonempty (Patch i b ρ) := by
  obtain ⟨G,π,⟨I⟩,⟨O⟩⟩ := identity_extension i b hb a
  exact ⟨⟨G,π,I,O⟩⟩

include hw hd hs hb hc h hr u P in
theorem sequence : Nonempty (Tower D.map W) := by
  have hd' : Dense (i.val.base ⁻¹' W)ᶜ := dense_open i hd
  have k (n : ℕ) : Over (P n).map W :=
    Patch.modification hw hb hc (P n) h hr (u.initial_over (analytic_preimage hw i) hd' n)
  refine ⟨{
    level := fun n => (P n).obj
    initial := fun n => (P n).map
    edge := fun n => Patch.lift hc (P (n+1)) (P n) (u.edge n) (u.next n).symm
    tail := fun n => Patch.lift hc D (P n) (u.tail n) (u.factor n).symm
    start := ?_
    next := fun n => (Patch.down hc (P (n+1)) (P n) _ _).symm
    stage := ?_
    compatible := ?_
    factor := fun n => (Patch.down hc D (P n) _ _).symm
    finite := ?_ }⟩
  · have s := small_over (P 0).inner (P 0).outer h hr hw hd hs hb (empty_subset _) u.start
    rwa [image_empty] at s
  · intro n
    obtain ⟨Z,hz,a⟩ := Parallel.centre u n
    exact .inr ⟨_,Patch.lift_stage hs hb hc _ _ _ _ (k n) hz a,Patch.support (P n) hz⟩
  · intro n
    refine Patch.ext D ?_ ?_ hc
    · rw [← Category.assoc,Patch.left,Patch.left,Category.assoc,Patch.left,u.compatible,
        Category.assoc]
    · rw [← Category.assoc,Patch.right,Patch.right,Patch.right]
  · intro K hK
    have hcompact := compact_preimage_open i (show W ∩ K ⊆ range i.val.base from
      inter_subset_left.trans hs) (hK.inter_left (analytic_closed hw))
    filter_upwards [u.finite _ hcompact] with n hn
    obtain ⟨B,hB,ht,he⟩ := hn
    have hv : B ⊆ (u.initial n).val.base ⁻¹' (i.val.base ⁻¹' W) :=
      hB.trans (preimage_mono sdiff_subset)
    have hz : B ⊆ (u.initial n).val.base ⁻¹' (i.val.base ⁻¹' (W \ K)) := by
      intro x hx
      have a := hB hx
      exact ⟨a.1,fun p => a.2 ⟨a.1,p⟩⟩
    exact ⟨_, Patch.support (P n) hz,Patch.lift_over hs hb hc _ _ _ _ (k n) hv ht,
      Patch.lift_over hs hb hc _ _ _ _ (k n) hv he⟩

end Extend

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
