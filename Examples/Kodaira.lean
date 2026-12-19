import ANNS.ChapterIII.Kodaira

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

open CategoryTheory CategoryTheory.Limits ANNS.ChapterIII ANNS.ChapterII
open ComplexGeometry HolBundle Presentation Hodge Dolbeault

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {A : Atlas X} (L : Object A 1) (h : L.data.Metric) (hp : h.IsPositive)
  {n : ℕ} (b : A.Pure n)

include hp

example (q : ℕ) (hq : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of X) _ ⊤ q).obj (Kodaira.canonicalSheaf L)) :=
  Kodaira.theorem_2_119 L h hp q hq

example : Cartan.PositiveVanishing (canonicalTwist b L).sheaf :=
  theorem_2_119_pure b L h hp

example (q : ℕ) : Subsingleton (sheafH (canonicalTwist b L).data (q + 1)) :=
  kodaira_linear b L h hp _ (Nat.succ_pos q)

example (x : X) (i : Fin n) : eigenvalue (curvatureMetric h hp b) h x i = 1 :=
  eigenvalue_curvature h hp b x i
