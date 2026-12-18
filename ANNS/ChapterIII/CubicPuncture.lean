module

public import ANNS.ChapterIII.CubicGlobal
public import ANNS.ChapterIII.OpenRegularity

/-! # ANNS III.2.47. The projective inverse as a holomorphic retraction off the two exceptional directions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

open AnalyticGeometry AnalyticGeometry.Branches

def source : Opens (P 1) :=
  ⟨{p | nu p ≠ node},isClosed_singleton.isOpen_compl.preimage nu_regular.continuous⟩

def target : Opens (P 2) where
  carrier := {q | q ≠ node ∧ inverse q ∈ source}
  is_open' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨h,hq⟩
    exact inter_mem (isClosed_singleton.isOpen_compl.mem_nhds h)
      ((inverse_regular h).1.preimage_mem_nhds (source.isOpen.mem_nhds hq))

theorem source_iff (p : P 1) : p ∈ source ↔ p ≠ param 1 ∧ p ≠ param (-1) := by
  change nu p ≠ node ↔ _
  rw [ne_eq,node_iff,not_or]

theorem target_iff {q : P 2} (h : q ∈ curve) : q ∈ target ↔ q ≠ node :=
  ⟨And.left,fun hn ↦ ⟨hn,show nu (inverse q) ≠ node from fun he ↦ hn ((nu_inverse h hn).symm.trans he)⟩⟩

def embed (p : source) : target := ⟨nu p.val,(target_iff (nu_mem p.val)).mpr p.property⟩

def projectBack (q : target) : source := ⟨inverse q.val,q.property.2⟩

theorem embed_left : Function.LeftInverse projectBack embed :=
  fun p ↦ Subtype.ext (inverse_nu p.property)

theorem embed_range : Set.range embed = Subtype.val ⁻¹' curve := by
  ext q
  refine ⟨?_,fun h ↦ ⟨projectBack q,Subtype.ext (nu_inverse h q.property.1)⟩⟩
  rintro ⟨p,rfl⟩
  exact nu_mem p.val

theorem embed_regular :
    ((standard 1).openAtlas source).Regular ((standard 2).openAtlas target) embed := by
  intro p
  rw [to_open_iff]
  exact (regular_open (F := nu) fun _ ↦ rfl).mpr (nu_regular _)

theorem back_regular :
    ((standard 2).openAtlas target).Regular ((standard 1).openAtlas source) projectBack := by
  intro q
  rw [to_open_iff]
  exact (regular_open (F := inverse) fun _ ↦ rfl).mpr (inverse_regular q.property.1)

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
