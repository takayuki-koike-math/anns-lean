module

public import ANNS.ChapterIII.OpenLaurent
public import ANNS.ChapterIII.OpenPicardAtlas

/-! # ANNS III.2, pp. 515 and 517–518. Mittag–Leffler on an open Riemann surface, in scalar coordinates. -/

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

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard ANNS.ChapterIII.FiberExpansion.CechOne
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {ι : Type}
  {V : ι → Opens X} {P : ι → X → ℂ} {x : X}

open TranslationCurve (chart center good_chart_iff chart_good)
variable [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] [NoncompactSpace X]
    (b : M.Pure 1) {S : Set X}

include b in
theorem hol_vanish (q : ℕ) (hq : 0 < q) : Subsingleton (Hs (functions M) q) :=
  structure_vanish (example_2_31_i M.manifold) (stein b) q hq

theorem mittag_leffler_germs (hc : IsClosed S) (hd : IsDiscrete S) (p : S → X → ℂ)
    (hp : ∀ i,meromorphicAt b (p i) i.val) :
    ∃ f : X → ℂ,(∀ i,MeromorphicOn (f ∘ (chart b i).symm) (chart b i).target) ∧
      (∀ x ∉ S,M.Good f x) ∧ ∀ i,M.Good (f - p i) i.val := by
  obtain ⟨f,hm,hf,hh⟩ := mittag_leffler_of_vanishing (hol_vanish b 1 one_pos) hc hd hp
  refine ⟨f,fun i z hz => ?_,hf,hh⟩
  have h := change_chart (hm _) ((chart b i).map_target hz)
  rwa [(chart b i).right_inv hz] at h

/-- ANNS pp. 517–518. Each point may have its own order and arbitrary coefficients.
The last assertion identifies the whole prescribed principal part in the local parameter. -/
theorem mittag_leffler (hc : IsClosed S) (hd : IsDiscrete S) (n : S → ℕ)
    (a : ∀ i,Fin (n i) → ℂ) :
    ∃ f : X → ℂ,(∀ i,MeromorphicOn (f ∘ (chart b i).symm) (chart b i).target) ∧
      (∀ x ∉ S,M.Good f x) ∧
      ∀ i : S,AnalyticAt ℂ ((f ∘ (chart b i.val).symm) -
        principalPart (chart b i.val i.val) (a i)) (chart b i.val i.val) := by
  obtain ⟨f,hm,hf,hh⟩ := mittag_leffler_germs b hc hd
    (fun i => localPart b i.val (a i)) (fun i => local_meromorphic b i.val (a i))
  exact ⟨f,hm,hf,fun i => local_expansion b i.val (a i) (hh i)⟩

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
