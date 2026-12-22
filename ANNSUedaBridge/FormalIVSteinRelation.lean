module

public import ANNSUedaBridge.FormalIVGermRelation
public import ANNSUedaBridge.FormalIVRowOpen

/-! # ANNS IV.2.16. Global relations generating the kernel at a prescribed analytic stalk -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Division Oka.Grauert Oka.Stein

theorem stein_relation (h : IsComplexSpace R) (u : SteinOpen (ThickModel.functions h) U)
    (k : Coherent M) (s : I → Coherence.Sec M U) (b : x ∈ U) :
    ∃ (J : Type) (_ : Fintype J) (r : J → I → Division.Fun R U),
      (∀ j, linMap s (r j) = 0) ∧
      ∀ z, equation b s z = 0 → ∃ c : J → LocalRing R x, linMap (cols b r) c = z := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  have c := (coherentRing_iff_oka _).mp h.coherent
  obtain ⟨J,t,r,V,j,v,q,m⟩ := Relations.open_kernel
    (ThickModel.thickening h) u c ((coherent_iff_oka _).mp k) s
      (isCompact_singleton (x := x)) (singleton_subset_iff.mpr b)
  refine ⟨J,t,r,fun i => ?_,fun z hz => ?_⟩
  · have y := q i
    simp only [lin,Oka.Transfer.rst_id] at y
    exact y
  obtain ⟨A,l,a,d,e,p⟩ := local_relation s b z hz
  obtain ⟨W,i,w,f⟩ := ThickModel.atlas h x (A ⊓ V) ⟨a,v (mem_singleton _)⟩
  let i₁ : W ≤ A := i.trans inf_le_left
  let i₂ : W ≤ V := i.trans inf_le_right
  have y : linMap (cutRow (i₁.trans l) s) (cutVec i₁ d) = 0 := by
    rw [← cut_twice l i₁ s,← cutting_linear i₁,p]
    exact Oka.Transfer.rst_zero _ _
  obtain ⟨g,o⟩ := m W i₂ f (cutVec i₁ d) y
  have a' : linMap (A := Division.Fun R W) (cutCols (i₂.trans j) r) g = cutVec i₁ d := by
    funext t
    rw [linear_apply,Finset.sum_apply]
    exact congrFun o t
  have eq := congrArg (coord w) a'
  rw [coord_sum,cols_cut,coord_cut] at eq
  exact ⟨_,eq.trans e⟩

end FormalModules

end ANNS.ChapterIV.SteinLimit
