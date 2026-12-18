module

public import Oka.ProjectiveFamilyEvaluation
public import Oka.CokernelProduct

/-! The special fibre is an extension of the marked ideal by a skyscraper sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


theorem restrict_zero (p : Base) (s : Coeff A.R U) :
    pull (sliceMap p).ringMap U (ρ A.R le_top (z p) * s) = 0 := by
  apply (vanishes_iff _).mpr
  intro x hx
  rw [map_mul,z_value,show x.val.val.2 = p.val from congrArg Subtype.val hx,sub_self,zero_mul]

theorem into_evaluate : into b D ≫ evaluate b D = 0 := by
  ext U
  exact Subtype.ext (restrict_zero (U := U.unop) b 1)

abbrev specialRow := ShortComplex.mk (into b D) (evaluate b D) (into_evaluate b D)

theorem special_exact : (specialRow b D).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (mono_into b D) (epi_evaluate b D)
  apply (Transfer.exact_iff _).mpr
  intro U t ht x hx
  let s : Sec (J b D) U := t
  have he : pull (sliceMap b).ringMap U s.val = 0 :=
    congrArg (fun r : Sec (O.vanishingIdeal D) (pre (slice b) U) => r.val) ht
  obtain ⟨V,i,hxV,d,hd⟩ := project_division _ ((vanishes_iff _).mp he) x hx
  exact ⟨V,i,hxV,d,Subtype.ext hd⟩

def specialIso : cokernel (into b D) ≅ special b D :=
  CokernelProduct.quotientIso (special_exact b D)

abbrev extraRow := CokernelProduct.row (inc b D) (into b D)

theorem extra_exact : (extraRow b D).ShortExact :=
  have := mono_into b D
  CokernelProduct.shortExact _ _

def middleIso : (extraRow b D).X₂ ≅ reduction b D b :=
  eqToIso (by
    change cokernel (inc b D ≫ into b D) = cokernel (operator b D b)
    rw [inc_into])

end Oka.Grauert.ProjectiveFamily
