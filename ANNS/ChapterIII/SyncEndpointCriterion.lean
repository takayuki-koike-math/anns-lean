module

public import ANNS.ChapterIII.SyncEndpointCones

/-! # ANNS III.2.71–72. Recovering the two ends of one and the same modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
variable {ι : Type*} [Preorder ι] {cuts : ι → LowerSet ℚ}
variable [IsDirectedOrder ι]

namespace OrderedBlowups

variable [Nonempty ι]

theorem source_iff (a : OrderedBlowups π Z) (f : Monotone cuts) :
    Nonempty (IsLimit (a.sourceCone f)) ↔ ∀ t ∈ a.changes ⊤, ∃ i, t ∈ cuts i := by
  have e := a.sourceComparison f
  have w := a.upper_iff f (C := ⊤) (fun _ => le_top)
  constructor
  · rintro ⟨p⟩ t ht
    exact w.mp ⟨p.ofIsoLimit e⟩ t ht LowerSet.mem_top
  intro h
  obtain ⟨p⟩ := w.mpr fun t b _ => h t b
  exact ⟨p.ofIsoLimit e.symm⟩

theorem target_iff (a : OrderedBlowups π Z) (f : Antitone cuts) :
    Nonempty (IsColimit (a.targetCocone f)) ↔ ∀ t ∈ a.changes ⊤, ∃ i, t ∉ cuts i := by
  have e := a.targetComparison f
  have w := a.lower_iff f (B := ⊥) (fun _ => bot_le)
  constructor
  · rintro ⟨p⟩ t ht
    exact w.mp ⟨p.ofIsoColimit e.symm⟩ t ht LowerSet.notMem_bot
  intro h
  obtain ⟨p⟩ := w.mpr fun t b _ => h t b
  exact ⟨p.ofIsoColimit e⟩

theorem source_ext (a : OrderedBlowups π Z) (f : Monotone cuts)
    (h : ∀ t ∈ a.changes ⊤, ∃ i, t ∈ cuts i) {v w : S ⟶ T}
    (e : ∀ i, v ≫ a.fromSource (cuts i) = w ≫ a.fromSource (cuts i)) : v = w :=
  ((a.source_iff f).mpr h).some.hom_ext fun i => e i.unop

theorem target_ext (a : OrderedBlowups π Z) (f : Antitone cuts)
    (h : ∀ t ∈ a.changes ⊤, ∃ i, t ∉ cuts i) {v w : R ⟶ S}
    (e : ∀ i, (a.level (cuts i)).proj ≫ v = (a.level (cuts i)).proj ≫ w) : v = w :=
  ((a.target_iff f).mpr h).some.hom_ext e

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
