import ANNS.ChapterIII.HolomorphicDiskCriterion
import ANNS.ChapterIII.ComplexMaximumPrinciple

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry.Potentials

-- III.2.88. The forward implication holds for every complex space.
#check disk_necessary
#check disk_criterion_smooth_reduction

variable {R : LocRingSpC} [CompactSpace R.space] [ConnectedSpace R.space]
    {u : R.space → WithBot ℝ}

-- Combine the disk test with III.2.91 on a compact connected complex manifold.
example (hm : IsComplexManifold R) (hu : UpperSemicontinuous u) (hd : DiskTest R u) :
    ∃ M : WithBot ℝ, ∀ y, u y = M :=
  lemma_2_91 ((disk_criterion_manifold hm hu).mpr hd)

-- On a general complex space this route uses the singular germ hypothesis
-- in III.2.88. The constancy theorem itself takes only plurisubharmonicity.
example (fn : SingularDiskInput) (h : IsComplexSpace R)
    (hu : UpperSemicontinuous u) (hd : DiskTest R u) :
    ∃ M : WithBot ℝ, ∀ y, u y = M :=
  lemma_2_91 ((theorem_2_88 fn h hu).mpr hd)
