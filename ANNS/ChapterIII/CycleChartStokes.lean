module

public import ANNS.ChapterIII.ChartTestDifferential
public import ANNS.ChapterIII.FrameTestComplex
public import ANNS.ChapterIII.ComplexDensity

/-! # ANNS III.2.100. Actual Stokes on singular cycles for arbitrary compactly supported Dolbeault test tensors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

variable (q : R.space)

def Extension (η : Field (Bidegree.Test Ω) n) (f : Test h a C K r) : Prop :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  scalarForm C f.val = ChartTest.extend (a.coord q) (Frame.form r η)

theorem extension (ho : (Ω : Set (H n)) ⊆ (a.coord q).target)
    (η : Field (Bidegree.Test Ω) n) : ∃ f : Test h a C K r,Extension h a C K q η f := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  obtain ⟨hk,ht⟩ := Frame.support_form (d := r) η
  exact ChartTest.exists_test (a.coord q) (a.orientedCover.smooth q) (Frame.form r η)
    C K (Frame.smooth η).contDiffOn (ht.trans ho) hk

theorem stokes (hp : 0 < p) (ho : (Ω : Set (H n)) ⊆ (a.coord q).target)
    (η : Field (Bidegree.Test Ω) n) :
    ∃ f : Test h a C K (p*2), Extension h a C K q
      (onTests Ω .hol η + onTests Ω .anti η) f ∧ s.current h a b C K f = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  cases p with
  | zero => omega
  | succ p =>
    let k := p.succ * 1 + p
    obtain ⟨g,hg⟩ := extension (r := k) h a C K q ho η
    refine ⟨testDCLM C K g,?_,?_⟩
    · obtain ⟨hk,ht⟩ := Frame.support_form (d := k) η
      have hw := ChartTest.testD_extend (a.coord q) (a.orientedCover.smooth q)
        (Frame.form k η) C K (Frame.smooth η) (ht.trans ho) hk g hg
      rw [Frame.form_d] at hw
      exact hw
    have hclosed : ∀ j,currentD (p := k) C K j (s.current h a b C K) = 0 :=
      s.current_closed h a b C K
    have he := DFunLike.congr_fun (hclosed 1) g
    rw [currentD_apply] at he
    simp at he
    exact he

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
