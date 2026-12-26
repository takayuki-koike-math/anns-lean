module

public import ANNSUedaBridge.Koike410PTransport
public import ANNSUedaBridge.Koike410PRefinement
public import ANNSUedaBridge.Koike410PCoefficient
public import ANNSUedaBridge.Koike410PDescent

/-! # ANNS V.4.10. A second-order defining system produces a holomorphic affine section -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

open Ueda Ueda.Geometry ANNS.ChapterIV.SmoothCurve
namespace Ruled

local notation "E₂" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)
variable [T2Space X] [T2Space Y] [Nonempty Y]
    (b : A.Pure 1) (D : Presentation B J L)

theorem section_of_attains (f : FlatPrimitive.Flat D.U (slope D)) :
    letI := surface b D
    letI := manifold b D
    (system b D f).Attains 2 → D.HasSection := by
  let := surface b D
  let := manifold b D
  rintro ⟨K,Ψ,T,σ,m,d⟩
  choose k hk using fun x : X =>
    mem_iUnion.mp (T.covers (show infinity D x ∈ range (infinity D) from mem_range_self _))
  choose W r ho hw hs hr he using fun x =>
    lift_first m (k x) (infinity D x) ⟨mem_range_self _,hk x⟩
  let U (i : X) := infinity D ⁻¹' W i
  have sub : ∀ i : X, U i ⊆ D.U (σ (k i)) :=
    fun i _ h => (infinity_source _).mp (m.sub _ (hs i h))
  apply glue_section (D := D) (U := U) (σ := σ ∘ k) (r := fun i => r i ∘ infinity D)
    (fun i => (ho i).preimage (continuous_infinity D)) (fun i => ⟨i,hw i⟩) sub
  · intro i x hx
    exact ((scalar_iff b D).mpr
      ((hr i).contMDiffAt ((ho i).mem_nhds hx))).comp (regular_infinity D x)
  intro i j x hi hj
  obtain ⟨c,hc,hd⟩ := lift_second m d (k i) (k j) (infinity D x)
    ⟨mem_range_self _,hs i hi,hs j hj⟩
  apply coefficient_identity (sub i hi) (sub j hj)
    ((hr i).continuousOn.continuousAt ((ho i).mem_nhds hi))
    ((hr j).continuousOn.continuousAt ((ho j).mem_nhds hj)) hc
  filter_upwards [(ho i).mem_nhds hi,(ho j).mem_nhds hj,hd] with p hpi hpj a
  rw [he i p hpi,he j p hpj] at a
  exact a

theorem section_of_order [CompactSpace X] (f : FlatPrimitive.Flat D.U (slope D)) :
    letI := surface b D
    letI := manifold b D
    HasOrder (range (infinity D)) 2 → D.HasSection := by
  let := surface b D
  let := manifold b D
  let := separated D
  intro h
  exact section_of_attains b D f
    ((ANNS.ChapterIV.SmoothCurve.System.attains_iff
      (smooth b D) (center_compact D) (order_one b D f) (by decide : 0 < 2)).mpr h)

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
