module

public import ANNS.ChapterIII.SiuConstruction

/-! # ANNS III.2.103. Level sets and identification of the intrinsic decomposition -/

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

open Components AnalyticGeometry.Codimension

/-- Content of the assertions following (175). Each formula holds for *any*
expansion satisfying positivity, weak convergence and the residual dimension test. -/
structure Identified (T : Current h a C K) (S : Global h.chart.atlas)
    (D : Decomposition h a C K) : Prop where
  countable : (Function.support D.1).Countable
  positive : ∀ P : Function.support D.1,0 < D.1 P.val
  components : ∀ P : Component R,P ∈ Function.support D.1 ↔
    ∃ c : ℝ,0 < c ∧ P.val ∈ Components.components R (level S c)
  layers : ∀ c : ℝ,0 < c → LocallyFinite fun i : {P : Component R // c ≤ D.1 P} ↦ i.val.val
  infimum : ∀ P : Component R,D.1 P = sInf (currentNumber S '' P.val)
  genericValue : ∀ P : Component R,Generic R P (fun x ↦ currentNumber S x = D.1 P)
  denseValue : ∀ P : Component R,Dense {x : P.val | currentNumber S x.val = D.1 P}
  weak : ∀ F : Family h a C K ((n-1)*2),Terms h a C K F → ∀ f : FormTest h a C K,
    HasSum (fun P : Function.support D.1 ↦ (D.1 P.val : ℂ) * F.term P.val f)
      (T f - D.2 f)
  absolute : ∀ F : Family h a C K ((n-1)*2),Terms h a C K F → ∀ f : FormTest h a C K,
    Summable fun P ↦ ‖(D.1 P : ℂ) * F.term P f‖

structure Conclusion (T : Current h a C K) (S : Global h.chart.atlas) : Prop where
  loci : ∀ c : ℝ,0 < c → IsClosed (level S c) ∧ AnalyticSubset R (level S c) ∧
    1 ≤ codim R (level S c)
  decomposition : ∃! D,IsDecomposition h a C K T D
  identify : ∀ D,IsDecomposition h a C K T D → Identified h a C K T S D


variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}


theorem conclusion_of_bound (hl : LocalPotentials h a C K) (hb : PrimeBound h a C K)
    (hi : AnalyticInput h a C K) (hr : SingleRemoval h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) (hf : Terms h a C K F) :
    Conclusion h a C K U₀ S := by
  have ha := hi.levels hn hu hs
  refine ⟨fun c hc ↦ ⟨level_closed a hn S c,ha c hc,
    codim_global h (ha c hc) (level_interior a hn S hc)⟩,
    construct hl hb hi hr hn hu hs hf,?_⟩
  intro D hd
  have he := hd.coefficient hl hb hr hn hu hs hf
  have hsup : Function.support D.1 = primes h S := by
    rw [he,support_divisorial h a hn]
  have hg (P : Component R) : Generic R P (fun x ↦ currentNumber S x = D.1 P) := by
    rw [he]
    exact generic_weight (example_2_31_i h) (number_nonneg a hn S) ha P
  refine ⟨hsup.symm ▸ primes_countable h a hn S ha,hd.active,?_,?_,?_,hg,
    fun P ↦ (hg P).dense (example_2_31_i h),fun _ hf' ↦ formula_175 hd hf',
    fun _ hf' ↦ hd.absolute hn hf'⟩
  · intro P
    rw [hsup]
    exact primes_iff h a hn S
  · intro c hc
    rw [he]
    exact layers_finite h a hn ha hc
  · intro P
    exact congrFun he P

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
