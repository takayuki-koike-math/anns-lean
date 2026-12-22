module

public import ANNSUedaBridge.OrderChange

/-! # ANNS IV.8.3. Products of local equations and coordinates are holomorphic jets. -/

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

variable {V : Opens C} (i : J) (hi : V ≤ A.W i)

theorem local_product (s : S V 0) (n : ℕ) :
    (localPredicate (E := ℂ × ℂ) C (n+1)).pred (U := V)
      (fun p => mult A p.val i (hi p.property) n (s.val p)) := by
  apply Infinitesimal.of_local
  intro p
  obtain ⟨r⟩ := s.exists_nearRepresentative p
  let D := A.domain i ∩ r.domain
  have hd : IsOpen D := (A.isOpen i).inter r.isOpen
  have hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun x =>
      A.coord i x ^ (n+1) * r.func x) D :=
    (((A.holomorphic i).mono inter_subset_left).pow _).mul
      (r.holomorphic.mono inter_subset_right)
  refine ⟨D,hd,_,hf,?_⟩
  have e : Continuous (fun q : V => (q.val : X)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  filter_upwards [e.continuousAt.eventually
    (hd.mem_nhds (show (p.val : X) ∈ D from ⟨hi p.property,r.point_mem⟩))] with q hq
  refine ⟨hq,?_⟩
  have hq' : Ideal.Quotient.mk _ (Main.scalarPointGerm _ r.isOpen _ r.holomorphic
      (q.val : X) hq.2) = s.val q := r.represents _ ⟨q.val.property,hq.2⟩
  rw [← hq',mult_mk]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall (fun _ => rfl)

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
