module

public import ANNS.ChapterIII.ProductAtlas

/-! # ANNS III.2. Vector-valued holomorphic functions and evaluation on bundles -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] {u v : X → E}

theorem Good.postcomp {g : E → D} (hu : A.Good u x) (hg : AnalyticAt ℂ g (u x)) :
    A.Good (g ∘ u) x := by
  let a := A.chart x
  have h : AnalyticAt ℂ (u ∘ a.e.symm) (a.e x) := hu
  have he : AnalyticAt ℂ g ((u ∘ a.e.symm) (a.e x)) := by
    rw [Function.comp_apply,a.e.left_inv (A.mem _)]
    exact hg
  exact he.comp h

theorem Good.add (hu : A.Good u x) (hv : A.Good v x) : A.Good (u+v) x :=
  AnalyticAt.add hu hv

theorem Good.smul (hf : A.Good f x) (hu : A.Good u x) : A.Good (fun z ↦ f z • u z) x :=
  AnalyticAt.smul hf hu

theorem Good.clm_apply [CompleteSpace E] [CompleteSpace D]
    {L : X → E →L[ℂ] D} (hL : A.Good L x) (hu : A.Good u x) :
    A.Good (fun z ↦ L z (u z)) x := by
  let e := (A.chart x).e
  have hm : ContDiffAt ℂ ω (L ∘ e.symm) (e x) := AnalyticAt.contDiffAt hL
  have hv : ContDiffAt ℂ ω (u ∘ e.symm) (e x) := AnalyticAt.contDiffAt hu
  exact (hm.clm_apply hv).analyticAt

theorem regular_plain {f : X → H n} :
    A.RegularAt (plain n) f x ↔ A.Good f x :=
  ⟨fun h ↦ h.2,fun h ↦ ⟨h.continuousAt,h⟩⟩

theorem product_action {L : X → H n →L[ℂ] H m} (hL : A.Good L x) (v : H n) :
    (A.prod (plain n)).RegularAt (A.prod (plain m)) (fun z ↦ (z.1,L z.1 z.2)) (x,v) := by
  apply (fst _ _ (x,v)).pair
  apply regular_plain.mpr
  exact (hL.comp (fst _ _ (x,v))).clm_apply (regular_plain.mp (snd _ _ (x,v)))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
