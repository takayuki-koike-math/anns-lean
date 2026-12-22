module

public import ANNS.ChapterIII.RossiIdeal

/-! # ANNS III.2.188. The coherent quotient in (223) and its stalk kernel -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Rossi

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open ThickModel
open Oka.Grauert (moduleSupport)
open Oka.Grauert.IdealFamily

open scoped Topology
variable {M : SheafOfModules.{0} (structureSheaf R)}

variable {A : Set R.space}

theorem generated (h : IsComplexSpace R) (a : AnalyticSubset R A) :
    Local (family R A) := by
  rw [family_eq R A h]
  exact Oka.Grauert.IdealFamily.analytic (thickening h) (atlas h)
    ((ThickModel.analytic_iff h).mp a)

theorem coherent (h : IsComplexSpace R) (a : AnalyticSubset R A) (m : Coherent M) (μ : ℕ) :
    Coherent (thickQuotient h A M μ) :=
  (coherent_iff_oka _).mpr (((generated h a).pow (thickening h) μ).coherent
    (thickening h) R.scalar ((coherent_iff_oka _).mp m))

/-- Equality of the kernel with the μ-th ideal multiple on every stalk. -/
theorem kernel (h : IsComplexSpace R) (a : AnalyticSubset R A) (m : Coherent M) (μ : ℕ)
    (p : R.space) (v : Oka.Grauert.ComplexStalk.G R.scalar M p) :
    let _ := Oka.Grauert.StalkRing.ring (thickening h) p
    let _ := Oka.Grauert.StalkModule.structureAt R.scalar M p
    Oka.Grauert.ComplexStalk.morph R.scalar p (toQuotient h A M μ) v = 0 ↔
      v ∈ (family R A p)^μ • (⊤ : Submodule (Oka.Grauert.StalkRing.stalk (structureSheaf R) p)
        (Oka.Grauert.ComplexStalk.G R.scalar M p)) :=
  ((generated h a).pow (thickening h) μ).kernel (thickening h) R.scalar
    ((coherent_iff_oka _).mp m).1 v

variable {E : Set T.space}

theorem exceptional_analytic (h : IsComplexSpace R) (k : IsComplexSpace T)
    (f : R ⟶ T) (e : E.Finite) : AnalyticSubset R (f.val.base ⁻¹' E) := by
  let := k.hausdorff
  let g := OkaSpace.holomorphic h k f
  let P := Oka.Grauert.Components.along (thickening k) E
  have l : Local P := Oka.Grauert.IdealFamily.analytic (thickening k) (atlas k)
    ((atlas k).analytic_finite e)
  have t := (l.pulled g.lift).analytic (thickening h) (atlas h)
  have eq : zeros (pulled g.lift P) = f.val.base ⁻¹' E :=
    (zeros_pulled g.lift P (atlas h) (atlas k)).trans
      (congrArg _ (show zeros P = E from zeros_along (thickening k) e.isClosed))
  exact (ThickModel.analytic_iff h).mpr ((congrArg (Oka.Stein.AnalyticSubset (functions h)) eq).mp t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Rossi

