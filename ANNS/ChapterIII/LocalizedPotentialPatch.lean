module

public import ANNS.ChapterIII.LocalizationTransition


/-! # ANNS III.2.103, 118. A patch of a local plurisubharmonic potential reproduces the full action -/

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

open Atlas Plurisubharmonic
open Bidegree (action)

theorem sub (U : Opens R.space) :
    patchRegion h a b U ≤ Lelong.domain h a b := fun _ hz ↦ hz.1

structure Piece (T₀ : Current h a C K) (b : R.space) where
  base : Opens R.space
  mem : b ∈ base
  inside : (base : Set R.space) ⊆ (a.coord b).source
  weight : R.space → WithBot ℝ
  valid : Valid h.chart.atlas base weight
  represents : action (patchRegion h a b base) (localCurrent ⟨n,a.coord b⟩ base weight) =
    read h a C K b (sub h a b base) T₀

variable {h a C K} {T₀ : Current h a C K}

theorem valid_of_coord {u : R.space → WithBot ℝ} (hi : (U : Set R.space) ⊆ (a.coord b).source)
    (hu : PotentialCurrent.Potential (patchRegion h a b U) (u ∘ (a.coord b).symm)) :
    Valid h.chart.atlas U u := by
  constructor
  · intro y hy
    apply (psh_iff (a.admitted b) (hi hy)).mpr
    exact ⟨_,(patchRegion h a b U).isOpen,mem_coords (a := ⟨n,a.coord b⟩) (hi hy) hy,hu.psh⟩
  intro y hy
  apply (closure_coords (a := ⟨n,a.coord b⟩) (hi hy)).mp
  exact hu.dense (mem_coords (a := ⟨n,a.coord b⟩) (hi hy) hy)

include i in
theorem from_coord (hx : a.coord b b ∈ Ω) {u : H n → WithBot ℝ} (hu : PotentialCurrent.Potential Ω u)
    (he : action Ω (PotentialCurrent.current Ω u) = read h a C K b i T₀) :
    Nonempty (Piece h a C K T₀ b) := by
  let e := a.coord b
  let U : Opens R.space := ⟨e.source ∩ e ⁻¹' (Ω : Set (H n)),e.isOpen_inter_preimage Ω.isOpen⟩
  have hi : (U : Set R.space) ⊆ e.source := inter_subset_left
  have hr : Ω = patchRegion h a b U := by
    ext z
    change z ∈ Ω ↔ z ∈ e.target ∧ e.symm z ∈ e.source ∧ e (e.symm z) ∈ Ω
    refine ⟨fun hz ↦ ⟨i hz,e.map_target (i hz),by rwa [e.right_inv (i hz)]⟩,?_⟩
    rintro ⟨hz,_,ht⟩
    rwa [e.right_inv hz] at ht
  obtain ⟨hp,ep⟩ := potential_congr hu (v := (u ∘ e) ∘ e.symm)
    (fun z hz ↦ (congrArg u (e.right_inv (i hz))).symm)
  rw [ep] at he
  have general (V : Opens (H n)) (iv : V ≤ Lelong.domain h a b) (hv : V = patchRegion h a b U)
      (hp : PotentialCurrent.Potential V ((u ∘ e) ∘ e.symm))
      (he : action V (PotentialCurrent.current V ((u ∘ e) ∘ e.symm)) = read h a C K b iv T₀) :
      Nonempty (Piece h a C K T₀ b) := by
    subst V
    exact ⟨⟨U,⟨a.mem b,hx⟩,hi,u ∘ e,valid_of_coord b hi hp,he⟩⟩
  exact general Ω i hr hp he

theorem exists_piece (ht : Siu.Positive h a C K T₀) : Nonempty (Piece h a C K T₀ b) := by
  have hn := ht.pure.1
  obtain ⟨S,hs,he⟩ := read_components (b := b) le_rfl (by omega) ht
  have hx : a.coord b b ∈ Lelong.domain h a b := (a.coord b).map_source (a.mem b)
  obtain ⟨D,hd,i,u,hu,e⟩ := LocalDolbeault.Regularization.lemma_2_118_psh hx hs
  exact from_coord b i hd hu (by rw [← e]; exact read_restrict le_rfl he i)

end Localized

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
