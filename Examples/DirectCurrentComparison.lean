import ANNS.ChapterIII.DirectCurrentComparison

/- DirectDivisorIntegration -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ComplexTangent
open AnalyticGeometry.Integration Reduction Dimension
open Source (Centers Test)
open scoped ENat
variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open DivisorCurrent
open LocRingSpC
variable (D : Weil.Divisor R) (f : Sections R.space ⊤) (hf : Lelong.Regular f)
    (T : StrongDual ℂ (Test h a C K ((n-1)*2)))

example : Terms h a C K (RegularIntegration.primeFamily h a C K) :=
  RegularIntegration.prime_terms h a C K

example : IsDivisorIntegral h a C K D (RegularIntegration.divisor h a C K D) :=
  RegularIntegration.divisor_isIntegral h a C K D

example : IsDivisorIntegral h a C K D T ↔ RegularIntegration.DivisorFormula h a C K D T :=
  RegularIntegration.isDivisorIntegral_iff_formula

example : Lelong.Formula h a C K f hf
    (RegularIntegration.divisor h a C K (Lelong.div h f hf)) :=
  Lelong.of_divisor (RegularIntegration.divisor_isIntegral _ _ _ _ _)
end

/- DirectDivisorRepresentative -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ComplexTangent
open AnalyticGeometry.Integration Reduction Dimension
open Source (Centers Test)
open scoped ENat
variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open ComplexGeometry.DivisorMetric HolBundle.Presentation
open AnalyticGeometry.Integration.Lelong.LocalFormula
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    [T2Space X] [SecondCountableTopology X]
    (D : Weil.Divisor A.object) (g : (divisorBundle D).data.Metric)
    (r : A.Pure n) (C₀ : Centers A.manifold (chartDim r)) (K₀ : CompactExhaustion X)

example (q : X) (u : Adapted D) :
    let d := adaptedWindow D r q u
    ReadsCurrent A.manifold (chartDim r) C₀ K₀
      (RegularIntegration.divisor A.manifold (chartDim r) C₀ K₀ D) q
      (curvature g d + dd d.domain (logD D g ∘ d.e.symm)) :=
  formula_195_direct D g r q C₀ K₀ u

example : CurrentDR.Integrable (divisorBundle D).data (logD D g) :=
  (lemma_2_139_direct D g r C₀ K₀).1

example : CurrentDR.ofClosed (divisorBundle D).data 2 (intrinsicD D) = imageD D :=
  (lemma_2_139_direct D g r C₀ K₀).2.2.2
end

/- DirectIntegral -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ComplexTangent
open AnalyticGeometry.Integration Reduction Dimension
open Source (Centers Test)
open scoped ENat
variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

variable (ha : AnalyticSubset R A) (hd : ∀ z, localDim (subspace R A) z = p) (hp : p ≤ n)
    (T : StrongDual ℂ (Test h a C K (p*2))) (s : Source R A)
    (b : s.smooth.chart.atlas.Pure p)

example : ∃! T, IsIntegral h a C K A p T :=
  theorem_2_96_direct h a C K ha hd hp

example : IsIntegral h a C K A p T ↔ RegularIntegration.IsRegularIntegral h a C K A p T :=
  isIntegral_iff_regular

example : IsIntegral h a C K A p (s.current h a b C K) :=
  isIntegral h a C K s b ha hp

example (ht : IsIntegral h a C K A p T) : T = s.current h a b C K :=
  ht.eq_current s b

example : s.Computes h a b C K T ↔ IsIntegral h a C K A p T :=
  (RegularIntegration.model_formula_iff s h a b C K ha hp T).trans isIntegral_iff_regular.symm
end

/- DirectLelongPoincare -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ComplexTangent
open AnalyticGeometry.Integration Reduction Dimension
open Source (Centers Test)
open scoped ENat
variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open DivisorCurrent
open LocRingSpC
variable (D : Weil.Divisor R) (f : Sections R.space ⊤) (hf : Lelong.Regular f)

example : ∃! T, IsDivisorIntegral h a C K D T :=
  remark_2_98_direct h a C K D

example : ∃! T, Lelong.Formula h a C K f hf T :=
  Lelong.theorem_2_99_direct h a C K f hf

example (hn : PureDim R n) :
    let a₀ := (pure_iff h.chart).mp hn
    ∃! T, Lelong.Formula h a₀ (Source.centers h a₀) (Source.exhaustion h a₀) f hf T :=
  Lelong.theorem_2_99_standard h f hf hn

example : ∃! L : Weil.Divisor R →+ StrongDual ℂ (Test h a C K ((n-1)*2)),
    ∀ D, IsDivisorIntegral h a C K D (L D) :=
  remark_2_98_hom_direct h a C K
end

/- DirectSiuDecomposition -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ComplexTangent
open AnalyticGeometry.Integration Reduction Dimension
open Source (Centers Test)
open scoped ENat
variable {R : LocRingSpC} {A : Set R.space} {p n : ℕ}
    (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Siu Atlas.Potential

variable (T : Siu.Current h a C K) (ht : Siu.Positive h a C K T)
    (S : Global h.chart.atlas) (hs : Represents h a C K T S)
    (D : Decomposition h a C K) (hd : IsDecomposition h a C K T D)

include ht in
example : Siu.Result h a C K T := SiuLevels.theorem_2_103_direct ht

include ht in
example : ∃! D, IsDecomposition h a C K T D :=
  (SiuLevels.theorem_2_103_direct ht).decomposition

include ht hs in
example : Conclusion h a C K T S :=
  (SiuLevels.theorem_2_103_direct ht).for_potential hs

include ht hs hd in
example : Identified h a C K T S D :=
  ((SiuLevels.theorem_2_103_direct ht).for_potential hs).identify D hd

include ht hs hd in
example (f : FormTest h a C K) :
    HasSum (fun P : Function.support D.1 ↦ (D.1 P.val : ℂ) *
      RegularIntegration.integral h a C K P.val.property.1
        (DivisorCurrent.prime_dimension h a P.val).2 f) (T f - D.2 f) :=
  (SiuLevels.formula_175_direct ht hs hd f).1
end

/- DirectSubsetTrace -/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

namespace OnSubset
open AnalyticGeometry.Intersection
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X)
    {Z : Set A.object.space} (ha : AnalyticSubset A.object Z) (hc : IsCompact Z)
    (s : Source A.object Z) (b : s.smooth.chart.atlas.Pure p)

variable (T₀ : StrongDual ℂ (Source.Test A.manifold (chartDim a) C K (p*2)))
    (ht : IsIntegral A.manifold (chartDim a) C K Z p T₀)
    (χ : Cutoff A.manifold (chartDim a) Z) (f : Fin p → Factor A)


include ha hc ht in
example {g : Fin p → Factor A} (e : ∀ i, cl (f i) = cl (g i)) :
    evaluateOn a C K T₀ χ f = evaluateOn a C K T₀ χ g :=
  classes a C K ha hc T₀ ht χ f e

include ha hc ht in
example {C' : Centers A.manifold (chartDim a)} {K' : CompactExhaustion X}
    {T' : StrongDual ℂ (Source.Test A.manifold (chartDim a) C' K' (p*2))}
    (ht' : IsIntegral A.manifold (chartDim a) C' K' Z p T')
    (χ' : Cutoff A.manifold (chartDim a) Z) :
    evaluateOn a C K T₀ χ f = evaluateOn a C' K' T' χ' f :=
  choices a C K ha hc T₀ ht χ f ht' χ'

include ht in
example : evaluateOn a C K T₀ χ f = number ha hc s b (List.ofFn f) :=
  model a C K ha hc s b T₀ ht χ f

open Reduction Dimension
open scoped ENat

include C K ha hc in
example (hd : ∀ z, localDim (subspace A.object Z) z = p) (hp : p ≤ n) :
    ∃! v : ℂ, ∀ (C' : Centers A.manifold (chartDim a)) (K' : CompactExhaustion X)
      (T' : StrongDual ℂ (Source.Test A.manifold (chartDim a) C' K' (p*2))),
      IsIntegral A.manifold (chartDim a) C' K' Z p T' →
      ∀ (χ' : Cutoff A.manifold (chartDim a) Z) (g : Fin p → Factor A),
      (∀ i, Picard.c1 (example_2_31_i A.manifold) (Line.cl (f i).obj) =
          Picard.c1 (example_2_31_i A.manifold) (Line.cl (g i).obj)) →
      evaluateOn a C' K' T' χ' g = v :=
  unique_intersection a C K ha hc f hd hp

end OnSubset

end ANNS.ChapterIII.ComplexGeometry.CurveMass
end
