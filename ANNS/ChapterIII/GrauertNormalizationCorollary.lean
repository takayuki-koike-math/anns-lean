module

public import ANNS.ChapterIII.NormalizationTheorem
public import ANNS.ChapterIII.ProperDirectImage
public import ANNS.ChapterIII.ThreeLemma
public import ANNS.ChapterIII.SpaceCoherence

/-! # ANNS v1.2, pp. 509–510. Normalization and degree zero of Grauert's theorem

We keep the sheaf of locally bounded holomorphic functions on the regular locus
and the derived direct image on the original ringed spaces. The proof only uses
the finite map and its module comparison from the normalization construction.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Coherence
open ThickModel
open scoped Oka.Transfer

variable {X Y : LocRingSpC}

/-- The finite-map case after III.2.169, in the notation of II.3.99. -/
theorem finite_direct_coherent (f : X ⟶ Y) (h : IsComplexSpace X) (k : IsComplexSpace Y)
    (hf : Atlas.Ramification.FiniteMap f) {F : SheafOfModules.{0} (structureSheaf X)}
    (hF : Coherent F) : Coherent ((Modules.direct (ringed f)).obj F) :=
  coherent_direct f h k hf.1 hF

namespace Normalization

variable (h : IsComplexSpace X) (r : Reduced X)

local instance : (Modules.direct (ringed (ν h r))).Additive := additive_direct (ν h r)

/-- The degree-zero derived image of the structure sheaf of the normalization
is the weakly holomorphic sheaf, as a module on the original space. -/
def zerothIso :
    ((Modules.direct (ringed (ν h r))).rightDerived 0).obj
      (SheafOfModules.unit (structureSheaf (space h r))) ≅ sheaf h r :=
  (Oka.Grauert.zeroth (Modules.mapRing (ringed (ν h r))) _).trans (direct_module h r)

/-- The implication in the paragraph bridging pp. 509 and 510. This version
uses the actual constructed normalization and has no normalization argument. -/
theorem via_grauert : Coherent (sheaf h r) :=
  (theorem_2_169 (ν h r) (source_complex h r) h (finite_map h r).1
    (source_complex h r).coherent 0).of_iso (zerothIso h r)

/-- The same conclusion for any normalization with the module identification. -/
theorem IsNormalization.coherent_via_direct {h : IsComplexSpace X} {r : Reduced X}
    {f : Y ⟶ X} (n : IsNormalization h r f) : Coherent (sheaf h r) := by
  obtain ⟨e⟩ := n.direct
  exact (finite_direct_coherent f n.complex h n.finite n.complex.coherent).of_iso e

end Normalization

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
