module

public import ANNS.ChapterII.PlaneDolbeaultMap

/-! # ANNS Exercise II.1. The Dolbeault sequence on plane domains -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Metric

namespace ANNS.ChapterII

open scoped ContDiff Manifold
open FunctionRegularity SheafModules CauchyOperator ANNS.OneVariable.Radial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace PlaneDolbeault

variable {Ω : Opens ℂ} {U V : Opens (TopCat.of Ω)}

theorem d_epi (Ω : Opens ℂ) : Epi (d Ω) := by
  apply (epi_iff_local_lifting _ _).mpr
  intro U s x hx
  let g : (smooth Ω).ring U := s
  obtain ⟨f,hf,h⟩ := primitive (coord_range U) ((smooth_iff g.val).mp g.property)
    (Set.mem_range_self (⟨x,hx⟩ : U))
  obtain ⟨W,hw,ho,hxw⟩ := _root_.mem_nhds_iff.mp h
  let V : Opens (TopCat.of Ω) := U ⊓ ⟨Subtype.val ⁻¹' W,ho.preimage continuous_subtypeVal⟩
  let t : (smooth Ω).ring V := ⟨fun y ↦ f (coord y),of_plane hf.contDiffOn⟩
  refine ⟨V,inf_le_left,⟨t,?_⟩,hx,hxw⟩
  apply Subtype.ext
  funext y
  have e : barred f (coord y) = extFun g.val (coord y) := hw y.property.2
  exact (barred_congr (pull_eq t.val f y (fun _ ↦ rfl))).trans
    (e.trans (ext_coord g.val ⟨y.val,y.property.1⟩))

/-- Its sections are characterized as precisely the holomorphic functions below. -/
abbrev O (Ω : Opens ℂ) := kernel (d Ω)

abbrev row (Ω : Opens ℂ) : ShortComplex (SheafOfModules.{0} (scalars Ω).sheaf) :=
  ShortComplex.mk (kernel.ι (d Ω)) (d Ω) (kernel.condition _)

theorem shortExact (Ω : Opens ℂ) : (row Ω).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (d Ω)) (by infer_instance) (d_epi Ω)

abbrev underlyingRow {X : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{0})
    (S : ShortComplex (SheafOfModules.{0} R)) :=
  S.map (toTopSheaf R)

theorem underlying_shortExact {X : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{0})
    (S : ShortComplex (SheafOfModules.{0} R)) (h : S.ShortExact) :
    (underlyingRow R S).ShortExact :=
  h.map_of_exact (toTopSheaf R)

theorem exercise_II_1_ii (Ω : Opens ℂ) :
    (underlyingRow (scalars Ω).sheaf (row Ω)).ShortExact :=
  underlying_shortExact _ _ (shortExact Ω)

theorem coeff_zero_iff (g : (smooth Ω).ring U) :
    coeff g = 0 ↔ DifferentiableOn ℂ (extFun g.val) (Set.range (coord (U := U))) := by
  constructor
  · intro he z hz
    obtain ⟨y,rfl⟩ := hz
    have hy := congrArg (fun f : (smooth Ω).ring U ↦ f.val y) he
    exact ((holomorphic_iff ((at_point g y).differentiableAt (by simp))).mpr hy).differentiableWithinAt
  · intro hh
    apply Subtype.ext
    funext x
    exact (holomorphic_iff ((at_point g x).differentiableAt (by simp))).mp
      ((hh.analyticAt ((coord_range U).mem_nhds (Set.mem_range_self x))).differentiableAt)

end PlaneDolbeault

end ANNS.ChapterII
