module

public import ANNS.ChapterIII.PerezContactSimplyConnected
public import ANNS.ChapterIII.PerezContactUniform
public import ANNS.ChapterIII.PerezContactInverse

/-! # ANNS III.3.24. The reparametrized neighborhoods are cofinal. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

open Collar

variable {e : OpenPartialHomeomorph ℂ ℂ} {η : Circle ≃ₜ Circle}
    {p : PreservesUnitOrientation η}

/-- The inner containment uses the inverse conjugacy and its positive normal
speed, so that a complete round annulus is covered. -/
theorem round_inside (a : RealAnalytic η p) (v : Extends η H)
    (eq : ∀ z, e z = h (H z)) (l : 1 < r) :
    ∃ s : ℝ, 1 < s ∧ domain K h s ⊆ domain K e r := by
  obtain ⟨J,q,j,b⟩ := inverse_extension a v
  have c : ∀ᶠ z in outside, H (J z) = z := around (j.inverse v)
  obtain ⟨s,hs,t⟩ := extract ((maps_ring b j l).and c)
  refine ⟨s,hs,union_subset_union_right K ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨J w,(t w hw).1,(eq _).trans (congrArg h (t w hw).2)⟩

theorem reparam_inside (a : RealAnalytic η p) (v : Extends η H)
    (eq : ∀ z, e z = h (H z)) (l : 1 < r) :
    ∃ s : ℝ, 1 < s ∧ domain K e s ⊆ domain K h r := by
  obtain ⟨s,hs,t⟩ := extract (maps_ring a v l)
  refine ⟨s,hs,union_subset_union_right K ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨H w,t w hw,(eq _).symm⟩

theorem approaches (ex : Exterior K h) (a : RealAnalytic η p) (v : Extends η H)
    (eq : ∀ z, e z = h (H z)) : Approaches K e := by
  intro V ho i
  obtain ⟨r,hr,t⟩ := exterior_domains ex ho i
  obtain ⟨s,hs,b⟩ := reparam_inside (K := K) a v eq hr
  exact ⟨s,hs,b.trans t⟩

theorem compact_inside (ex : Exterior K h) (k : IsCompact K)
    (a : RealAnalytic η p) (v : Extends η H) (eq : ∀ z, e z = h (H z)) (l : 1 < r) :
    K ⊆ interior (domain K e r) := by
  obtain ⟨s,hs,t⟩ := round_inside (K := K) a v eq l
  exact ((exterior_param ex k hs).inside s hs).trans (interior_mono t)

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
