module

public import ANNS.ChapterIII.ParallelTails

/-! # ANNS III.2.71–72. One stabilization threshold on all slices of a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

variable {f : ∀ i, P.obj i ⟶ Q.obj i} {W U : Set P.total.space} {V : Set Q.total.space}

variable (t : ∀ i, Tower (f i) ((Q.enter i).val.base ⁻¹' V))

theorem Family.uniform (ha : AnalyticSubset Q.total V) (hd : Dense Vᶜ)
    {K : Set Q.total.space} (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ i, ∃ B ⊆ ((t i).initial n).val.base ⁻¹'
        ((Q.enter i).val.base ⁻¹' (V \ K)),
      Over ((t i).tail n) B ∧ Over ((t i).edge n) B := by
  have e : ∀ᶠ n in atTop, ∀ i ∈ Q.index '' K,
      ∃ B ⊆ ((t i).initial n).val.base ⁻¹' ((Q.enter i).val.base ⁻¹' (V \ K)),
        Over ((t i).tail n) B ∧ Over ((t i).edge n) B :=
    (eventually_all_finite (Q.compact_indices hk)).mpr fun i _ =>
      (t i).finite _ (Q.compact_slice hk i)
  filter_upwards [e] with n hn
  intro i
  by_cases hi : i ∈ Q.index '' K
  · exact hn i hi
  have a := analytic_preimage ha (Q.enter i)
  have d : Dense ((Q.enter i).val.base ⁻¹' V)ᶜ := Q.dense_iff.mp hd i
  refine ⟨_,?_,tail_over (t i) a d n,edge_over (t i) a d n⟩
  apply preimage_mono
  exact fun p hp => ⟨hp,fun hk' => hi ⟨_,hk',Q.index_enter i p⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
