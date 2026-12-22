module

public import ANNS.ChapterIII.DivisorRepresentative
public import ANNS.ChapterIII.WeilIntegration

/-! # ANNS III.2.139–140. Existence and uniqueness on the manifold test space and low dimensions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}


open Cartier Cartier.Twist PairFrame
variable [T2Space X] [SecondCountableTopology X] (D : Weil.Divisor A.object)

open AnalyticGeometry.Integration AnalyticGeometry.Integration.DivisorCurrent
open AnalyticGeometry.Integration.Lelong.LocalFormula
open AnalyticGeometry.Integration.Source (Centers Test)
variable (g : (divisorBundle D).data.Metric) (r : A.Pure n) (q : X)
    (C : Centers A.manifold (chartDim r)) (K : CompactExhaustion X)
    {T₀ : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}

def RepresentsDivisor (T : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))) : Prop :=
  IsDivisorIntegral A.manifold (chartDim r) C K D T ∧
  ∀ y : X,∀ u : Adapted D,
    ReadsCurrent A.manifold (chartDim r) C K T y
      ((intrinsicD D).val.val (adaptedWindow D r y u))

theorem represents_iff :
    RepresentsDivisor D r C K T₀ ↔ IsDivisorIntegral A.manifold (chartDim r) C K D T₀ :=
  ⟨And.left,fun ht => ⟨ht,fun y => reads_intrinsic D r y C K ht⟩⟩

theorem formula_unique (ht : RepresentsDivisor D r C K T₀) (u : Adapted D)
    (S : CoeffCurrent (adaptedWindow D r q u).domain) :
    ReadsCurrent A.manifold (chartDim r) C K T₀ q S ↔
      S = (intrinsicD D).val.val (adaptedWindow D r q u) :=
  ⟨fun v => v.unique (ht.2 q u),fun e => e.symm ▸ ht.2 q u⟩

theorem with_sources (hs : ∀ P : Weil.Component A.object,D.val P ≠ 0 →
    Nonempty (Source A.object P.val)) :
    ∃! T, RepresentsDivisor D r C K T := by
  simp only [represents_iff]
  exact of_active_sources _ _ _ _ D hs

theorem lemma_2_139_small (hn : n ≤ 1) :
    ∃! T, RepresentsDivisor D r C K T := by
  simp only [represents_iff]
  exact DivisorCurrent.small _ _ _ _ hn D

theorem general_existence (input : Resolution.DesingularizationInput) :
    ∃! T, RepresentsDivisor D r C K T := by
  simp only [represents_iff]
  exact remark_2_98 _ _ _ _ input D


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
