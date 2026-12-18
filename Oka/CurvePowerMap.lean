module

public import Oka.CurveMultiplicity
public import Oka.CurveFiniteFamily

/-! The branched covering z ↦ z^(n+1) of the complex plane. Properness, finiteness and regularity with no analytic hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PowerMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Parameter Curve
open LineSupport
local instance : LocallyCompactSpace Line := isClosed_univ.locallyCompactSpace
variable (n : ℕ)


def power (x : Line) : Line := ⟨x.val^(n+1),trivial⟩

theorem proper : IsProperMap (power n) := by
  have hp : IsProperMap (fun z : ℂ => z^(n+1)) := by
    apply isProperMap_iff_tendsto_cocompact.mpr
    refine ⟨continuous_id.pow _,?_⟩
    rw [← Metric.cobounded_eq_cocompact,tendsto_norm_atTop_iff_cobounded.symm]
    simp only [norm_pow]
    exact (tendsto_pow_atTop (Nat.succ_ne_zero n)).comp tendsto_norm_cobounded_atTop
  let e := Homeomorph.Set.univ ℂ
  exact e.symm.isProperMap.comp (hp.comp e.isProperMap)

abbrev f := TopCat.ofHom (X := Line) (Y := Line) ⟨power n,(proper n).continuous⟩

def hol : Map A A (f n) :=
  embeddedMap plane.model plane.model
    (u := power n) (fun _ => ⟨fun z => z^(n+1),analyticAt_id.pow _,Eventually.of_forall
      (fun _ => rfl)⟩) (proper n).continuous

abbrev family := liftReduced (hol n)
abbrev O := SheafOfModules.unit A.R

theorem finite : FiniteOver (f n) := by
  refine ⟨?_,fun _ _ hc => neighbourhood (proper n) hc⟩
  intro y
  have e : Fiber (f n) y =
      Subtype.val ⁻¹' (↑(Polynomial.nthRootsFinset (n+1) y.val) : Set ℂ) := by
    ext x
    change power n x = y ↔ x.val ∈ Polynomial.nthRootsFinset (n+1) y.val
    rw [Polynomial.mem_nthRootsFinset (Nat.succ_pos n),Subtype.ext_iff]
    rfl
  rw [e]
  exact (Finset.finite_toSet _).preimage Subtype.val_injective.injOn

theorem regular (p : Line) : Regular (family n) O (plane.parameter p) :=
  finite_regular plane plane (hol n) (finite n) p

theorem pull_origin :
    pull (hol n).ringMap ⊤ (plane.parameter origin) = plane.parameter origin ^ (n+1) := by
  apply A.ext
  intro x
  rw [(hol n).ev (V := ⊤),map_pow]
  change A.val (plane.parameter origin) (power n x.val) =
    A.val (plane.parameter origin) x.val ^ (n+1)
  rw [plane.value,plane.value]
  change x.val.val^(n+1) - 0 = (x.val.val - 0)^(n+1)
  rw [sub_zero,sub_zero]

end Oka.Grauert.PowerMap
