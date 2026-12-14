module

import ANNS.ChapterI.SphereIntegralFormula

/-! ANNS (19) and the cap-cover connecting isomorphism. -/

noncomputable section
open ANNS

open ANNS.Spheres CategoryTheory CategoryTheory.Limits ANNS.AlgebraicTopology
example (n : ℕ) : H (n+1) (n+1) ≅ Z := topDegree n
example {n q : ℕ} (hq : q ≠ 0) (h : q ≠ n) : IsZero (H n q) := off_degree n q hq h
example (a : Pi1 Circle 1) : circleH1 (Hurewicz.map (1 : Circle) a).toAdd = winding a :=
  circleH1_winding a
example (X : Type) [TopologicalSpace X] (U V : Set X)
    (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] (n : ℕ) (hn : n ≠ 0) :
    IntegralSingularHomology X (n+1) ≅ IntegralSingularHomology ↥(U ∩ V) n :=
  MayerVietoris.shift X U V hu hv hc n hn
