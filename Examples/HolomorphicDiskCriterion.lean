import ANNS.ChapterIII.HolomorphicDiskCriterion

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII CategoryTheory Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry.Potentials Plurisubharmonic.Space

example {R : LocRingSpC} (h : IsComplexSpace R) {u : R.space → WithBot ℝ}
    (hu : PshOn (base h) u univ) : DiskTest R u :=
  disk_necessary hu

example {R : LocRingSpC} (hm : IsComplexManifold R) {u : R.space → WithBot ℝ}
    (hu : UpperSemicontinuous u) (hd : DiskTest R u) :
    PshOn (base (example_2_31_i hm)) u univ :=
  (disk_criterion_manifold hm hu).mpr hd

example (fn : SingularDiskInput) {R : LocRingSpC} (h : IsComplexSpace R)
    {u : R.space → WithBot ℝ} (hu : UpperSemicontinuous u) :
    PshOn (base h) u univ ↔ DiskTest R u :=
  theorem_2_88 fn h hu
