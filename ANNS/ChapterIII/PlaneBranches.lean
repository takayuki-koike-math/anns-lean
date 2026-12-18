module

public import ANNS.ChapterIII.SurfaceBranches
public import ANNS.ChapterIII.TriangularChart
public import ANNS.ChapterIII.AxisDivisor
public import ANNS.ChapterIII.CuspVertical

/-! # ANNS III.2.73. The coordinate germs and the graphs x = y^k are distinct prime germs at the origin. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace PlanePair

open PlaneCusp Panel IsLocalRing Along Crossings
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

abbrev O := LocalRing plane PlaneCusp.origin
abbrev atZero : Panel.Sec Node.A →+* O := globalGerm plane PlaneCusp.origin
abbrev u : O := atZero x₀
abbrev v : O := atZero y₀

theorem u_prime : Prime u := axis_prime 0
theorem v_prime : Prime v := axis_prime 1

theorem u_ndvd_v : ¬u ∣ v := by
  change ¬ Node.parameter 0 0 ∣ Node.parameter 0 1
  rw [← map_dvd_iff Node.center,Node.center_parameter,Node.center_parameter]
  exact variable_distinct _ _ (by decide)

theorem v_ndvd_u : ¬v ∣ u := by
  change ¬ Node.parameter 0 1 ∣ Node.parameter 0 0
  rw [← map_dvd_iff Node.center,Node.center_parameter,Node.center_parameter]
  exact variable_distinct _ _ (by decide)

theorem graph_prime {k : ℕ} (hk : 0 < k) : Prime (v ^ k - u) := by
  let a := standard.shear k
  have he : LocalCoordinates.pull a.incl (y₀ ^ k - x₀) = x₀ := by
    apply value_ext (M := Node.A)
    intro z
    rw [Panel.pull_value (N := Node.A) (M := Node.A), map_sub, map_pow,
      axis_value,axis_value,axis_value]
    exact sub_sub_cancel (z 1 ^ k) (z 0)
  have hp : Prime (globalGerm plane a.origin (y₀ ^ k - x₀)) := by
    apply (MulEquiv.prime_iff (openStalk a.incl (0 : H 2))).mp
    change Prime (LocalCoordinates.localMap a.incl (0 : H 2)
      (globalGerm (plain 2).object (a.incl.val.base (0 : H 2)) (y₀ ^ k - x₀)))
    rw [local_global,he]
    exact u_prime
  rw [show a.origin = PlaneCusp.origin from standard.shear_origin hk,map_sub,map_pow] at hp
  exact hp

theorem separate (k : ℕ) : ¬u ∣ v ^ k - u := by
  intro hd
  have e := dvd_add hd (dvd_refl u)
  rw [sub_add_cancel] at e
  exact u_ndvd_v (u_prime.dvd_of_dvd_pow e)

end PlanePair

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
