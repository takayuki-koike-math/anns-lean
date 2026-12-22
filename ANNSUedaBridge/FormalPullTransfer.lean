module

public import ANNSUedaBridge.FormalPullLocal

/-! # ANNS IV.7.4. Pullback through locally varying lifts preserves sections. -/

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
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} 

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] {D : Set Y}
namespace Infinitesimal
variable {x : C} {y : D} {m n : ℕ}

variable {U : Opens C} {V : Opens D}

/-- Descent of a section through a family of local representatives. The
homeomorphism indexing the input avoids any choice of a global lift. -/
theorem transfer {R : Type} [TopologicalSpace R]
    (e : R ≃ₜ U) (d : R → V) (s : Section (E := ℂ × ℂ) D n V)
    (a : ∀ p : U, PointRing (E := ℂ × ℂ) C n p.val)
    (h : ∀ r, ∃ f : X → Y, ∀ᶠ q in 𝓝 r,
      ∃ F : PointMap (e q).val (d q).val, F.f = f ∧ F.jet n (s.val (d q)) = a (e q)) :
    (localPredicate (E := ℂ × ℂ) C n).pred a := by
  apply of_local
  intro p
  obtain ⟨r,rfl⟩ := e.surjective p
  obtain ⟨A⟩ := s.exists_nearRepresentative (d r)
  obtain ⟨f,hf⟩ := h r
  obtain ⟨F,rfl,_⟩ := hf.self_of_nhds
  have ho := A.isOpen.mem_nhds A.point_mem
  obtain ⟨W,hs,hW,hw⟩ := mem_nhds_iff.mp (F.hol.and (F.tends.eventually ho))
  have hh : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (A.func ∘ F.f) W := fun t ht =>
    ((A.holomorphic.contMDiffAt (A.isOpen.mem_nhds (hs ht).2)).comp t
      (hs ht).1).contMDiffWithinAt
  refine ⟨W,hW,A.func ∘ F.f,hh,?_⟩
  rw [← e.map_nhds_eq r,eventually_map]
  have he : Continuous (fun q => ((e q).val : X)) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp e.continuous)
  filter_upwards [hf,he.continuousAt.eventually (hW.mem_nhds hw)] with q hq hWq
  obtain ⟨G,hG,g⟩ := hq
  have hd : ((d q).val : Y) ∈ A.domain := by
    rw [← G.fixed,hG]
    exact (hs hWq).2
  have hr := A.represents _ ⟨(d q).val.property,hd⟩
  refine ⟨hWq,?_⟩
  rw [← g,show s.val (d q) = _ from hr.symm,G.jet_mk]
  apply congrArg
  apply Subtype.ext
  have hm := G.of_representative
    (s := Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic (d q).val hd)
    (g := A.func) rfl
  rw [hG] at hm
  exact hm

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
