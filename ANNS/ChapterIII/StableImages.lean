module

public import ANNS.ChapterIII.StableEscape
public import ANNS.ChapterIII.ExclusiveComponents
public import ANNS.ChapterIII.OkaProperImages

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Stages

variable {b : Stages R W}

/-- The tail images are locally finite even when the centres have no
uniform dimension bound. Properness and Remmert's theorem make their
union analytic on the original complex space. -/
theorem analytic_tail {Z : ∀ n, Set (b.level n).space}
    (a : ∀ n, Over (b.edge n) (Z n))
    (e : ∀ K : Set R.space, IsCompact K → ∀ᶠ n in atTop,
      ∀ x ∈ Z n, (b.initial n).val.base x ∉ K) (n : ℕ) :
    AnalyticSubset R (⋃ k : ℕ, (b.initial (n+k)).val.base '' Z (n+k)) := by
  apply Weil.locally_finite_union b.start.target
  · let := remark_2_30 b.start.target
    intro p
    obtain ⟨K,hc,hp⟩ := exists_compact_mem_nhds p
    obtain ⟨N,hN⟩ := eventually_atTop.1 (e _ hc)
    refine ⟨K,hp,(finite_Iio N).subset ?_⟩
    intro k hk
    obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := hk
    exact lt_of_not_ge fun h => hN (n+k) (le_trans h (Nat.le_add_left _ _)) x hx hy
  intro k
  have m := b.initial_over (n+k)
  exact analytic_proper_image _ m.source m.target (a (n+k)).analytic
    (m.proper.comp (analytic_closed (a (n+k)).analytic).isProperMap_subtypeVal)

/-- Only avoidance by the individual edges is needed. No lifts or common
exceptional sets for finite composites have to be supplied. -/
theorem Escapes.stabilizes (s : b.Escapes) : b.Stabilizes := by
  obtain ⟨Z,a,sub,e⟩ := s.choose
  apply b.stabilizes_of_centers
  intro K hk
  obtain ⟨N,hN⟩ := eventually_atTop.1 (e _ hk)
  filter_upwards [eventually_ge_atTop N] with n hn
  let D := ⋃ k : ℕ, (b.initial (n+k)).val.base '' Z (n+k)
  have h : AnalyticSubset R D := analytic_tail a e n
  refine ⟨(b.initial n).val.base ⁻¹' D,?_,analytic_preimage h _,?_⟩
  · intro y hy
    obtain ⟨k,x,hx,hxy⟩ := mem_iUnion.mp hy
    change (b.initial n).val.base y ∈ W \ K
    rw [← hxy]
    exact ⟨sub (n+k) hx,hN _ (hn.trans (Nat.le_add_right n k)) x hx⟩
  intro k
  refine ⟨Z (n+k),a (n+k),?_⟩
  intro x hx
  change (b.between n (n+k) (Nat.le_add_right n k) ≫ b.initial n).val.base x ∈ D
  rw [b.between_initial]
  exact mem_iUnion.mpr ⟨k,mem_image_of_mem _ hx⟩

theorem escapes_iff_stabilizes (b : Stages R W) : b.Escapes ↔ b.Stabilizes :=
  ⟨Escapes.stabilizes,Stabilizes.escapes⟩

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
