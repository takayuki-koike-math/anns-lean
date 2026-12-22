module

public import ANNSUedaBridge.LayerFree

/-! # ANNS IV.6.13. A common ambient factor represents the graded coefficient locally. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

variable (A : Cover C J Ω) (i : J)

variable (j : U ≤ patch A i)
include j

theorem local_factor (n : ℕ) (a : H U n) (x : U) :
    ∃ (W : Set X) (ho : IsOpen W) (_ : x.val.val ∈ W) (hs : W ⊆ A.domain i)
      (b : X → ℂ) (hb : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ b W),
      ∀ (q : U) (hq : q.val.val ∈ W),
        FormalCoefficient.quotient q.val (n+1) ((germ A i q.val.val (hs hq))^(n+1) *
          Main.scalarPointGerm _ ho b hb q.val.val hq) = a.val q := by
  let s : S U (n+1) := ⟨a.val,((degree_test _).mp a.property).1⟩
  obtain ⟨r⟩ := s.exists_nearRepresentative x
  let D := A.domain i ∩ r.domain
  have hd := (A.isOpen i).inter r.isOpen
  have hx : x.val.val ∈ D := ⟨j x.property,r.point_mem⟩
  have hg := (A.holomorphic i).mono (show D ⊆ A.domain i from inter_subset_left)
  have hf := r.holomorphic.mono (show D ⊆ r.domain from inter_subset_right)
  have he : Ideal.span {Main.scalarPointGerm D hd (A.coord i) hg x.val.val hx} =
      ideal C x.val.val := A.generates i _ ⟨x.val.property,hx.1⟩
  have hv : Main.scalarPointGerm D hd r.func hf x.val.val hx ∈ ideal C x.val.val ^ (n+1) := by
    have e : FormalCoefficient.quotient x.val (n+1)
        (Main.scalarPointGerm D hd r.func hf x.val.val hx) = a.val x :=
      r.represents _ ⟨x.val.property,hx.2⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((congrArg (lower x.val n) e).trans (value_zero a x))
  obtain ⟨W,b,ho,hp,hs,hb,he'⟩ := exists_local_factor_of_center_power C D hd (A.coord i)
    r.func hg hf x.val.val hx he (n+1) hv
  refine ⟨W,ho,hp,hs.trans inter_subset_left,b,hb,?_⟩
  intro q hq
  have e : FormalCoefficient.quotient q.val (n+1)
      (Main.scalarPointGerm _ r.isOpen r.func r.holomorphic q.val.val (hs hq).2) = a.val q :=
    r.represents _ ⟨q.val.property,(hs hq).2⟩
  refine Eq.trans (congrArg _ ?_) e
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [ho.mem_nhds hq] with y hy using (he' hy).symm

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
