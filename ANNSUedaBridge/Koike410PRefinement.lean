module

public import ANNSUedaBridge.Koike410PGenerator

/-! # ANNS V.4.10. Reading quadratic coefficients on an arbitrary compatible refinement -/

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

variable {M K : Type} [TopologicalSpace M] [ChartedSpace E₂ M] [IsManifold I₂ ∞ M]
    {C Ω Ψ : Set M} {S : ANNS.ChapterIV.SmoothCurve.System C J Ω}
    {T : ANNS.ChapterIV.SmoothCurve.System C K Ψ} {σ : K → J}

theorem lift_first (m : S.Matches T σ) (k : K) (z : M) (h : z ∈ C ∩ T.domain k) :
    ∃ (W : Set M) (r : M → ℂ), IsOpen W ∧ z ∈ W ∧ W ⊆ T.domain k ∧
      ContMDiffOn I₂ 𝓘(ℂ) ∞ r W ∧
      ∀ u ∈ W, T.coord k u = S.coord (σ k) u + S.coord (σ k) u ^ 2 * r u := by
  have hg := (S.holomorphic (σ k)).mono (m.sub k)
  have hf := (T.holomorphic k).sub hg
  have gen : Ideal.span {(Main.scalarPointGerm _ (T.isOpen k) _ hg z h.2)} = ideal C z :=
    S.generates _ _ ⟨h.1,m.sub k h.2⟩
  have mem : Main.scalarPointGerm _ (T.isOpen k) _ hf z h.2 ∈ ideal C z ^ 2 :=
    m.first k z h
  obtain ⟨W,r,ho,hz,hw,hr,he⟩ :=
    exists_local_factor_of_center_power C _ (T.isOpen k) _ _ hg hf z h.2 gen 2 mem
  refine ⟨W,r,ho,hz,hw,hr,fun u hu => ?_⟩
  have e : T.coord k u - S.coord (σ k) u = S.coord (σ k) u ^ 2 * r u := he hu
  exact sub_eq_iff_eq_add'.mp e

theorem lift_second (m : S.Matches T σ) (d : T.Order 2) (i j : K) (z : M)
    (h : z ∈ C ∩ (T.domain i ∩ T.domain j)) :
    ∃ c : M → ℂ, ContinuousAt c z ∧
      ∀ᶠ u in 𝓝 z, S.transition (σ i) (σ j) z * T.coord j u - T.coord i u =
        S.coord (σ j) u ^ 3 * c u := by
  let U := T.domain i ∩ T.domain j
  have ho : IsOpen U := (T.isOpen i).inter (T.isOpen j)
  have hs : U ⊆ S.domain (σ j) := fun _ h => m.sub j h.2
  have hg := (S.holomorphic _).mono hs
  have hf : ContMDiffOn I₂ 𝓘(ℂ) ∞
      (fun y => T.transition i j z * T.coord j y - T.coord i y) U :=
    (contMDiffOn_const.mul ((T.holomorphic j).mono inter_subset_right)).sub
      ((T.holomorphic i).mono inter_subset_left)
  have gen : Ideal.span {(Main.scalarPointGerm U ho _ hg z h.2)} = ideal C z :=
    S.generates _ _ ⟨h.1,hs h.2⟩
  have mem : Main.scalarPointGerm U ho _ hf z h.2 ∈ ideal C z ^ 3 :=
    d i j z h
  obtain ⟨W,c,hw,hz,_,hr,he⟩ :=
    exists_local_factor_of_center_power C U ho _ _ hg hf z h.2 gen 3 mem
  refine ⟨c,hr.continuousOn.continuousAt (hw.mem_nhds hz),?_⟩
  rw [← m.transition i j z h.2]
  exact (hw.eventually_mem hz).mono fun _ hy => he hy

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
