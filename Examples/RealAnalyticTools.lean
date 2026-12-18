import ANNS.ChapterIII.RealAnalyticTools

noncomputable section

open CategoryTheory TopologicalSpace Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Coherence ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII
open scoped Topology
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : LocRingSpC} {n m : ℕ} {S : Set R.space}

example (lo : RealTriangulation) (h : IsComplexManifold R) (hn : PureDim R n)
    (ha : AnalyticSubset R S) {B : Fin m → Set (vanishing R S).base}
    (hb : ∀ j, AnalyticSubset (vanishing R S).object (B j)) :
    Triangulates S (fun j ↦ (vanishing R S).j '' B j) :=
  theorem_2_55 lo h hn ha hb

example {Y : Type} [TopologicalSpace Y] {A : Set Y} {B : Fin m → Set Y}
    (ht : Triangulates A B) (hc : IsCompact A) (q : ℕ) :
    Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) :=
  (remark_2_56 ht).2.2 hc q

example (res : Gradient.PrincipalResolution n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Ω) :
    Gradient.Inequality f a Ω :=
  Gradient.theorem_2_57 res ho hf ha

example (d : ℕ) :
    Gradient.Inequality (fun x : ℝ ↦ x^d) 0 Set.univ :=
  Gradient.real_line Filter.univ_mem (analyticAt_id.pow d)

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {f : E → ℝ} (hf : AnalyticAt ℝ f a) (hd : fderiv ℝ f a ≠ 0) :
    Gradient.Inequality f a Set.univ :=
  Gradient.noncritical Filter.univ_mem hf hd
