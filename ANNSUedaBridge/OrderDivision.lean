module

public import ANNSUedaBridge.OrderProduct

/-! # ANNS IV.8.3. Local analytic division produces sections of the reduced structure sheaf. -/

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


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace System
variable {J : Type} {Ω : Set X} {m n : ℕ} (A : System C J Ω)
namespace Power

variable {V : Opens C} (h : interior C = ∅) (i : J) (hi : V ≤ A.W i)

include h in
theorem local_division (s : S V (n+1)) (f : ∀ p : V,R p.val 0)
    (e : ∀ p : V,mult A p.val i (hi p.property) n (f p) = s.val p) :
    (localPredicate (E := ℂ × ℂ) C 0).pred (U := V) f := by
  apply Infinitesimal.of_local
  intro p
  obtain ⟨r⟩ := s.exists_nearRepresentative p
  let W := A.domain i ∩ r.domain
  have hw := (A.isOpen i).inter r.isOpen
  have hp : (p.val : X) ∈ W := ⟨hi p.property,r.point_mem⟩
  have hg := (A.holomorphic i).mono (show W ⊆ A.domain i from inter_subset_left)
  have hf := r.holomorphic.mono (show W ⊆ r.domain from inter_subset_right)
  have he : Ideal.span {Main.scalarPointGerm W hw (A.coord i) hg p.val hp} =
      ideal C p.val.val :=
    A.generates i p.val ⟨p.val.property,hi p.property⟩
  have hv : Main.scalarPointGerm W hw r.func hf p.val hp ∈ ideal C p.val.val ^ (n+1) := by
    have a : Ideal.Quotient.mk _ (Main.scalarPointGerm W hw r.func hf p.val hp) =
        s.val p := r.represents _ ⟨p.val.property,hp.2⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg (lower p.val n)
      (a.trans (e p).symm)).trans (mult_lower _ _ _ _ _ _))
  obtain ⟨D,a,ho,hp',hs,ha,he'⟩ := exists_local_factor_of_center_power C W hw (A.coord i)
    r.func hg hf p.val hp he (n+1) hv
  refine ⟨D,ho,a,ha,?_⟩
  have hcont : Continuous (fun q : V => (q.val : X)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  filter_upwards [hcont.continuousAt.eventually (ho.mem_nhds hp')] with q hq
  refine ⟨hq,mult_injective A q.val i (hi q.property) h n ?_⟩
  rw [mult_mk,e]
  refine Eq.trans ?_ (r.represents _ ⟨q.val.property,(hs hq).2⟩)
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [ho.mem_nhds hq] with x hx using (he' hx).symm

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
