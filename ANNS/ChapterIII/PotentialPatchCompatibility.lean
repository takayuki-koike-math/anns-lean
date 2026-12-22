module

public import ANNS.ChapterIII.LocalizedPotentialPatch


/-! # ANNS III.2.103, 118. The test action enforces pluriharmonic differences on overlaps -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold



namespace Localized
open ChartScalarReconstruction Bundle ManifoldPullback OrientedAtlasIntegral ManifoldSimplexCurrents
open Bidegree.Frame Bidegree.Frame.Localization
open scoped TensorProduct ComplexConjugate
set_option maxRecDepth 4096

variable (b : R.space) {Ω Ω' : Opens (H n)} (i : Ω ≤ Lelong.domain h a b)

open Atlas
open Bidegree (action)
variable {h a C K b} {b' : R.space} {T₀ : Current h a C K}

theorem Piece.shrink (P : Piece h a C K T₀ b) (i : U ≤ P.base) :
    action (patchRegion h a b U) (localCurrent ⟨n,a.coord b⟩ U P.weight) =
      read h a C K b (sub h a b U) T₀ := by
  rw [← P.valid.restriction (a.admitted b) i]
  exact read_restrict (sub h a b P.base) P.represents (region_le _ i)

theorem Piece.compat (P : Piece h a C K T₀ b) (Q : Piece h a C K T₀ b')
    (hx : x ∈ P.base) (hy : x ∈ Q.base) :
    SameAt h.chart.atlas x P.weight Q.weight := by
  let U := P.base ⊓ Q.base
  have i : U ≤ P.base := inf_le_left
  have j : U ≤ Q.base := inf_le_right
  have hi : (U : Set R.space) ⊆ (a.coord b).source := fun _ h ↦ P.inside (i h)
  have hj : (U : Set R.space) ⊆ (a.coord b').source := fun _ h ↦ Q.inside (j h)
  have hp := P.valid.mono i
  have hq := Q.valid.mono j
  apply of_equal_chart hp hq (a.admitted b) _ (show x ∈ U from ⟨hx,hy⟩) (P.inside hx)
  conv_rhs => rw [change_current hq hq (a.admitted b) (a.admitted b') hi hj
    (fun _ _ ↦ SameAt.refl _ _ _)]
  apply Bidegree.action_ext
  intro φ w
  rw [P.shrink i]
  exact DFunLike.congr_fun (read_transport (sub h a b U) (sub h a b' U)
    (region_overlap h a hi hj) (Q.shrink j)).symm _

def gluePieces (F : ∀ b, Piece h a C K T₀ b) : Data h.chart.atlas where
  domain b := (F b).base
  center b := (F b).mem
  function b := (F b).weight
  valid b := (F b).valid
  compat b c _ := (F b).compat (F c)

theorem realizes_pieces (F : ∀ b, Piece h a C K T₀ b) (hn : 0 < n) :
    Represents h a C K T₀ (gluePieces F).toGlobal := by
  refine ⟨gluePieces F,rfl,fun b ↦ ?_⟩
  exact displays (sub h a b (F b).base) hn ((F b).valid.local (a.admitted b)) (F b).represents

theorem local_potentials (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) : LocalPotentials h a C K := by
  intro T₀ ht
  have hn := ht.pure.1
  let F := fun b ↦ Classical.choice (exists_piece b ht)
  exact ⟨_,realizes_pieces F (by omega)⟩

end Localized

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
