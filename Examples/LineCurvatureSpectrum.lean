import ANNS.ChapterIII.LineCurvatureSpectrum

open TopologicalSpace Bundle ANNS.ChapterIII ComplexTangent
open ComplexGeometry ComplexGeometry.HolBundle
open HolBundle.Presentation.Hodge

variable {X : Type} [TopologicalSpace X] 
    {A : Atlas X} {n q : ℕ} {b : A.Pure n}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    (g : Fundamental.Metric b) (h : P.Metric)

open MeasureTheory

open HodgeVolume
open scoped InnerProductSpace

example (i : Fin n) : Continuous (fun x ↦ eigenvalue g h x i) :=
  continuous_eigenvalue g h i

example (e : q ≤ n) : Bounds g h n q (gammaSum g h e) :=
  top_bounds g h e

example (hp : h.IsPositive) (e : q ≤ n) (hq : 0 < q) (x : X)
    (v : Fibre g h n q x) :
    (⟪inverseA g h (top_positive g h e hq hp) x v,v⟫_ℂ).re ≤
      (gammaSum g h e x)⁻¹ * ‖v‖ ^ 2 :=
  (formula_184 g h e hq hp x v).2.2

example (g' : Fundamental.Metric b) (U : Opens X) (v : P.MixedForm U)
    (hv : P.ofDegree n 0 v.val) (a : P.Inside U) (z : a.val.domain) :
    ((a.val.baseMetric g).m z).det * pointPair g h v v a z =
      ((a.val.baseMetric g').m z).det * pointPair g' h v v a z :=
  top_metric_independent g h g' hv a z
