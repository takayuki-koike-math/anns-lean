module

public import ANNS.ChapterIII.PointBlowupPowers
public import ANNS.ChapterIII.StrictComposition
public import ANNS.ChapterIII.CubicGlobal
public import ANNS.ChapterIII.RetractionImage
public import ANNS.ChapterIII.ProperInclusion
public import ANNS.ChapterIII.CrossingSlice

/-! # ANNS III.2.70. Irreducibility, smoothness, codimension one and SNC for the exceptional divisor. -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Atlas PointBlowup SmoothLocus

variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} (c : Center M p n)

open Dimension AnalyticGeometry.Codimension Crossings

variable [T2Space X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
theorem exceptional_irreducible : Components.Irreducible c.atlas.object c.divisor := by
  rw [show c.divisor = Set.range c.exceptional from c.over_center]
  exact Components.range_irreducible (Atlas.morphism c.hol_exceptional)
    (NodalCubic.projective_irreducible n)

omit [SecondCountableTopology X] in
theorem smooth_exceptional (z : c.space) (hz : z ∈ c.divisor) :
    SmoothLocus.At c.atlas.object c.divisor z n := by
  let q : c.divisor := ⟨z,hz⟩
  have hd : ModeledAt c.hypersurface.atlas.object q (c.hypersurface.atlas.dim q) :=
    c.hypersurface.atlas.modeledAt q
  rw [(c.dimensions q).1] at hd
  have h := SmoothLocus.of_embedding c.hypersurface.proper_embedding q hd
  rw [show Set.range (Subtype.val : c.divisor → c.space) = c.divisor from
    Set.ext fun z ↦ ⟨fun ⟨t,ht⟩ ↦ ht ▸ t.property,fun h ↦ ⟨⟨z,h⟩,rfl⟩⟩] at h
  exact h

omit [SecondCountableTopology X] in
theorem exceptional_codim : PureCodim c.atlas.object c.divisor 1 := by
  intro z hz
  have h : ModeledAt c.atlas.object z (n+1) :=
    (c.dimensions ⟨z,hz⟩).2.2 ▸ c.atlas.modeledAt z
  obtain ⟨q,e,hd⟩ := smooth_exceptional c z hz
  have hd' := (closed_germ (R := c.atlas.object) c.divisor q).symm.trans (Dimension.smooth hd)
  rw [e] at hd'
  simpa using atPoint_eq (Dimension.smooth h) hd'

def exceptionalPrime : Weil.Component c.atlas.object :=
  ⟨c.divisor,analytic_preimage (point_over c).analytic c.morphism,
    exceptional_irreducible c,exceptional_codim c⟩

theorem exceptional_snc : HasSNC (Principal.single (exceptionalPrime c)) := by
  rw [snc_iff c.manifold (single_effective _),single_support]
  constructor
  · intro z hz
    exact of_frame (c.adapted ⟨z,hz⟩)
  intro P hp
  rw [Principal.single_apply] at hp
  obtain rfl : P = exceptionalPrime c := by_contra fun hn ↦ hp (ite_eq_right hn)
  exact fun z hz ↦ ⟨n,smooth_exceptional c z hz⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
