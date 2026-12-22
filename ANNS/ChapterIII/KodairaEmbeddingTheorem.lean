module

public import ANNS.ChapterIII.KodairaRoot

/-! # ANNS III.2.136. The Kodaira embedding theorem in both directions, including mixed dimensions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

/-- No spanning condition on the sections is needed for this direction. -/
theorem positive_of_system {σ : H n →ₗ[ℂ] Global L} {F : X → ℙ ℂ (H n)}
    (hs : BySections σ F) (hi : A.Immersion (projective n) F) :
    ∃ h : L.data.Metric, h.IsPositive := by
  cases n with
  | zero =>
    let _ : IsEmpty X := ⟨fun x => no_projective_zero (F x)⟩
    exact ⟨L.data.metric_exists.some,fun _ z => isEmptyElim z⟩
  | succ n =>
    have hd := bySections_iff.mp hs
    have hi' : A.Immersion (ProjectiveAtlas.standard n) F := hi
    exact ⟨_,MetricTransfer.positive (M := dualLine n) hi' hd.pullbackIso
      (QuotientLine.metric n) (mini_2_26 n).2.2⟩

variable [T2Space X] [ParacompactSpace X]

theorem kodaira_converse (hm : 0 < m)
    {σ : H n →ₗ[ℂ] Global (HolBundle.Line.power L m)} {F : X → ℙ ℂ (H n)}
    (hs : BySections σ F) (hi : A.Immersion (projective n) F) :
    ∃ h : L.data.Metric, h.IsPositive := by
  obtain ⟨k,hk⟩ := positive_of_system _ hs hi
  exact ⟨_,root_positive L L.data.metric_exists.some k hm hk⟩

theorem positive_of_veryAmple_power (hm : 0 < m)
    (hp : VeryAmple (HolBundle.Line.power L m)) : ∃ h : L.data.Metric,h.IsPositive := by
  obtain ⟨_,_,h⟩ := hp.exists_basis
  exact kodaira_converse L hm h.sections h.embedding.immersion

omit [ParacompactSpace X] in
/-- ANNS III.2.136. For every sufficiently large exponent the complete linear
system embeds X in projective space. The converse only needs a single positive power. -/
theorem theorem_2_136 [CompactSpace X] :
    (∃ h : L.data.Metric,h.IsPositive) ↔
      ∃ m₀ : ℕ,∀ m ≥ m₀,VeryAmple (HolBundle.Line.power L m) := by
  constructor
  · rintro ⟨h,hp⟩
    exact kodaira_forward L h hp
  rintro ⟨k,hk⟩
  exact positive_of_veryAmple_power L (Nat.succ_pos k) (hk _ (Nat.le_succ _))

omit [ParacompactSpace X] in
theorem embedding_iff [CompactSpace X] :
    (∃ h : L.data.Metric,h.IsPositive) ↔
      ∃ (m : ℕ),0 < m ∧ ∃ (n : ℕ) (σ : H n →ₗ[ℂ] Global (HolBundle.Line.power L m))
        (F : X → ℙ ℂ (H n)), BySections σ F ∧ A.Embedding (projective n) F := by
  constructor
  · intro hp
    obtain ⟨k,hk⟩ := (theorem_2_136 L).mp hp
    obtain ⟨b,F,hF⟩ := (hk _ (Nat.le_succ k)).exists_basis
    exact ⟨_,Nat.succ_pos k,_,b.toLinearMap,F,hF.sections,hF.embedding⟩
  rintro ⟨m,hm,n,σ,F,hs,hi⟩
  exact kodaira_converse L hm hs hi.immersion

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
