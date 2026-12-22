import ANNS.ChapterIII.FornaessNarasimhan

open ANNS.ChapterIII ComplexGeometry DiskExtension Set
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials Plurisubharmonic Plurisubharmonic.Space

variable {R : LocRingSpC} (h : IsComplexSpace R) (u : R.space → WithBot ℝ)

example (hu : UpperSemicontinuous u) :
    PshOn (base h) u univ ↔ Potentials.DiskTest R u := DiskExtension.theorem_2_88 h hu

example (ht : Potentials.DiskTest R u) (hu : UpperSemicontinuous u) :
    PshOn (base h) u univ := (DiskExtension.disks_iff h).mpr ⟨hu,ht⟩

example : Potentials.SingularDiskInput := DiskExtension.singular_disk_input

#print axioms ANNS.ChapterIII.DiskExtension.theorem_2_88
#print axioms ANNS.ChapterIII.DiskExtension.local_extension
#print axioms ANNS.ChapterIII.DiskExtension.singular_disk_input
