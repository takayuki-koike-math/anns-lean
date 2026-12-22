module

public import ANNS.ChapterIII.StableControl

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

variable (b : Stages R W)

/-- For each compact K, each sufficiently late individual edge is a
modification over an analytic set avoiding K. The witnesses may depend
on K. -/
def Escapes : Prop :=
  ∀ K : Set R.space, IsCompact K → ∀ᶠ n in atTop,
    ∃ Z ⊆ (b.initial n).val.base ⁻¹' (W \ K), Over (b.edge n) Z

theorem edge_over (n : ℕ) :
    ∃ Z ⊆ (b.initial n).val.base ⁻¹' W, Over (b.edge n) Z := by
  rcases b.stage n with a | ⟨Z,a,hz⟩
  · exact ⟨_,empty_subset _,a⟩
  exact ⟨Z,hz,a.over⟩

variable {b}

theorem Stabilizes.escapes (s : b.Stabilizes) : b.Escapes := by
  intro K hk
  filter_upwards [s K hk] with n hn
  obtain ⟨Z,hz,a⟩ := hn
  exact ⟨Z,hz,a.choose⟩

/-- A simultaneous choice of analytic exceptional sets is automatic.
For each n maximize the exhaustion index at most n that can be avoided. -/
theorem Escapes.choose (s : b.Escapes) :
    ∃ Z : ∀ n, Set (b.level n).space,
      (∀ n, Over (b.edge n) (Z n)) ∧
      (∀ n, Z n ⊆ (b.initial n).val.base ⁻¹' W) ∧
      ∀ K : Set R.space, IsCompact K → ∀ᶠ n in atTop,
        ∀ x ∈ Z n, (b.initial n).val.base x ∉ K := by
  classical
  let := b.start.target.hausdorff
  let := b.start.target.countable
  let := remark_2_30 b.start.target
  let C := CompactExhaustion.choice R.space
  let P (n k : ℕ) := ∃ Z ⊆ (b.initial n).val.base ⁻¹' (W \ C k), Over (b.edge n) Z
  let I (n : ℕ) := (Finset.range (n+1)).filter (P n)
  have one (n : ℕ) : ∃ Z ⊆ (b.initial n).val.base ⁻¹' W, Over (b.edge n) Z ∧
      ∀ k ∈ I n, ∀ x ∈ Z, (b.initial n).val.base x ∉ C k := by
    by_cases h : (I n).Nonempty
    · obtain ⟨Z,hz,a⟩ := (Finset.mem_filter.mp (Finset.max'_mem (I n) h)).2
      refine ⟨Z,fun x hx => (hz hx).1,a,?_⟩
      intro k hk x hx hq
      exact (hz hx).2 (C.subset (Finset.le_max' _ _ hk) hq)
    obtain ⟨Z,hz,a⟩ := b.edge_over n
    exact ⟨Z,hz,a,fun k hk => False.elim (h ⟨k,hk⟩)⟩
  let Z := fun n => (one n).choose
  refine ⟨Z,fun n => (one n).choose_spec.2.1,fun n => (one n).choose_spec.1,?_⟩
  intro K hk
  obtain ⟨k,hs⟩ := C.exists_superset_of_isCompact hk
  filter_upwards [s _ (C.isCompact k),eventually_ge_atTop k] with n hn hnk
  have hi : k ∈ I n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnk),hn⟩
  exact fun x hx hq => (one n).choose_spec.2.2 k hi x hx (hs hq)

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
