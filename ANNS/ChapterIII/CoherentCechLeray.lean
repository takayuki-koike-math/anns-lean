module

public import ANNS.ChapterIII.CoherentCechClasses
public import ANNS.ChapterII.CechLerayComparison
public import Oka.CohomologyScalars

/-! # III.2.174. The Čech to sheaf comparison is complex linear for the original scalars -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology
open OrderedCech.Comparison Oka.Grauert.Serre

variable (M)

theorem smul_ordered (U : ι → Opens X) (q : ℕ) (z : ℂ) (a : Classes M U q) :
    ordered M U q (z • a) =
      hm U (mult M (X.scalars z)) q (ordered M U q a) := by
  obtain ⟨b,rfl⟩ := (boundaries M U q).range.mkQ_surjective a
  change ordered M U q (z • classMap M U q b) =
    hm U (mult M (X.scalars z)) q (ordered M U q (classMap M U q b))
  rw [← map_smul, ordered_class, ordered_class, cl_cm]
  rfl

def comparison (u : Leray (ab M) U) (q : ℕ) :
    let _ := complexModule X.scalars M q
    Classes M U q ≃ₗ[ℂ] (ab M).H q :=
  let _ := complexModule X.scalars M q
  { (ordered M U q).trans (AddEquiv.ofBijective (kappa (ab M) q u.1)
      (leray_bijective u q)) with
    map_smul' := by
      intro z a
      change kappa (ab M) q u.1 (ordered M U q (z • a)) =
        CategoryTheory.Sheaf.H.map (mult M (X.scalars z)) q
          (kappa (ab M) q u.1 (ordered M U q a))
      rw [smul_ordered, kappa_natural] }

theorem comparison_refine (r : Refines U V) (u : Leray (ab M) U) (v : Leray (ab M) V)
    (q : ℕ) (a : Classes M U q) :
    comparison M v q (onClasses M r q a) = comparison M u q a := by
  change kappa (ab M) q v.1 (ordered M V q (onClasses M r q a)) =
    kappa (ab M) q u.1 (ordered M U q a)
  rw [natural, kappa_refine r u.1 v.1]

theorem bijective (r : Refines U V) (u : Leray (ab M) U) (v : Leray (ab M) V)
    (q : ℕ) : Function.Bijective (onClasses M r q) := by
  have e : ⇑(onClasses M r q) = (comparison M v q).symm ∘ (comparison M u q) :=
    funext fun x ↦ (comparison M v q).eq_symm_apply.mpr (comparison_refine M r u v q x)
  rw [e]
  exact (comparison M v q).symm.bijective.comp (comparison M u q).bijective

end ANNS.ChapterIII.SectionTopology.Cech
