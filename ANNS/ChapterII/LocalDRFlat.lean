module

public import ANNS.ChapterII.LocalDRForms
public import ANNS.ChapterII.LocalDRSections
public import ANNS.ChapterI.NativeOpenParallelCohomology
public import ANNS.ChapterI.FlatMapSection

/-! # ANNS II.3.65, II.3.73. Resolving the sheaf of flat sections by native smooth forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

theorem shrink (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] (U : Opens X) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ContractibleSpace V := by
  let a := chartAt E x
  have hx' : x ∈ a.source := mem_chart_source E x
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    ((a.isOpen_inter_preimage_symm U.isOpen).mem_nhds
      (show a x ∈ a.target ∩ a.symm ⁻¹' (U : Set X) from
        ⟨a.map_source hx',show a.symm (a x) ∈ U by rw [a.left_inv hx']; exact hx⟩))
  let V : Opens E := ⟨Metric.ball (a x) ε,Metric.isOpen_ball⟩
  let : ContractibleSpace V := (convex_ball (a x) ε).contractibleSpace
    (Metric.nonempty_ball.mpr hε)
  refine ⟨OpenChartDomains.preimage a V,⟨hx',Metric.mem_ball_self hε⟩,?_,
    OpenChartDomains.preimage_contractible a V (fun _ hy ↦ (h hy).1)⟩
  intro y hy
  have e : a.symm (a y) ∈ U := (h hy.2).2
  rwa [a.left_inv hy.1] at e


theorem Diagram.of_contractible (D : Diagram E X)
    (h : ∀ (U : Opens X) [ContractibleSpace U] (p : ℕ) (α : (D.P (p+1)).obj U),
      (D.d (p+1)).component U α = 0 → ∃ β, (D.d p).component U β = α) :
    D.Primitives := by
  intro n U x hx s hs
  obtain ⟨V,hxV,i,hV⟩ := shrink E U x hx
  refine ⟨V,hxV,i,h V n _ ?_⟩
  rw [(D.d (n+1)).natural,hs,map_zero]

section Flat

open BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def forms : Diagram E M where
  P := NativePrimalPresheaf.presheaf A
  w := Forms.weights A
  d := NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A)
  square n U := NativeOpenFlat.d_square c hc A U n

theorem forms_primitives : (forms c hc A).Primitives :=
  (forms c hc A).of_contractible (fun U _ ↦ NativeOpenFlat.contractible_primitive c hc A U)

abbrev flatSheaf := (forms c hc A).H0

theorem forms_resolution :
    LocalResolution (Coeff M) (localToSmooth 𝓘(ℝ,E) M ⊤)
      (forms c hc A).K (forms c hc A).ι :=
  (forms c hc A).resolution (forms_primitives c hc A)

end Flat

end ANNS.ChapterII.LocalDeRham
