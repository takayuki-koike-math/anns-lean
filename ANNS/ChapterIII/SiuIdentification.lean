module

public import ANNS.ChapterIII.SiuConclusion
public import ANNS.ChapterIII.PrimeRemoval

/-! # ANNS III.2.103. Siu decomposition for a given family of integration currents -/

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


variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

variable {D : Decomposition h a C K}

theorem splitting (hl : LocalPotentials h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hf : Terms h a C K F) (hw : ∀ P,0 ≤ w P)
    (hv : Positive h a C K V₀) (hs' : Represents h a C K V₀ S')
    (ht : WeakSum F w (U₀ - V₀)) (P : Component R) :
    divisorial h S P = w P + divisorial h S' P :=
  weight_split hl (prime_bound hl hn) (removal h a C K hn) hn hu hs hf hw hv hs' ht P

theorem IsDecomposition.weights (hd : IsDecomposition h a C K U₀ D)
    (hl : LocalPotentials h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) (hf : Terms h a C K F) :
    D.1 = divisorial h S :=
  hd.coefficient hl (prime_bound hl hn) (removal h a C K hn) hn hu hs hf

theorem IsDecomposition.eq (hd : IsDecomposition h a C K U₀ D)
    {D' : Decomposition h a C K} (hd' : IsDecomposition h a C K U₀ D')
    (hl : LocalPotentials h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hf : Terms h a C K F) : D = D' := by
  obtain ⟨S,hs⟩ := hl _ hu
  exact hd.unique hd' hl (prime_bound hl hn) (removal h a C K hn) hn hu hs hf

theorem IsDecomposition.reindex (hd : IsDecomposition h a C K U₀ D)
    (hf : Terms h a C K F) {ι : Type} (e : ι ≃ Function.support D.1)
    (f : FormTest h a C K) :
    HasSum (fun i ↦ (D.1 (e i).val : ℂ) * F.term (e i).val f) (U₀ f - D.2 f) :=
  e.hasSum_iff.mpr (formula_175 hd hf f)

theorem of_terms (hl : LocalPotentials h a C K)
    (hi : AnalyticInput h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) (hf : Terms h a C K F) :
    Conclusion h a C K U₀ S :=
  conclusion_of_bound hl (prime_bound hl hn) hi (removal h a C K hn) hn hu hs hf

def Result (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) (T : Current h a C K) : Prop :=
  ∃! S,Represents h a C K T S ∧ Conclusion h a C K T S

theorem with_terms (hl : LocalPotentials h a C K) (hi : AnalyticInput h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀) (hf : Terms h a C K F) :
    Result h a C K U₀ := by
  obtain ⟨S,hs⟩ := hl _ hu
  exact ⟨S,⟨hs,of_terms hl hi hn hu hs hf⟩,fun _ hh ↦ hh.1.unique hs⟩

theorem Result.decomposition (hr : Result h a C K U₀) : ∃! D,IsDecomposition h a C K U₀ D := by
  obtain ⟨_,⟨_,hc⟩,_⟩ := hr
  exact hc.decomposition

theorem Result.for_potential (hr : Result h a C K U₀) (hs : Represents h a C K U₀ S) :
    Conclusion h a C K U₀ S := by
  obtain ⟨_,⟨ht,hc⟩,_⟩ := hr
  exact ht.unique hs ▸ hc

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
