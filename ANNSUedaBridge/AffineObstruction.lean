module

public import ANNSUedaBridge.AffineStrictFiber
public import ANNS.ChapterIII.HolomorphicImmersion

/-! # ANNS V.4.10. Higher-dimensional obstruction on every compact level. -/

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
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}


variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable {p : Gauge D}
namespace Patch
variable (P : Patch p)

/-- Fix the normalized holomorphic coordinate. The second constraint is
*one* holomorphic equation, even at a critical point of the local primitive. -/
theorem slice (hy : D.π y ∈ P.V) :
    ∃ L : X → Y, L (D.π y) = y ∧ A.ImmersionAt B L (D.π y) ∧
      ∀ᶠ z in 𝓝 (D.π y), P.f z = P.f (D.π y) → p.ψ (L z) = p.ψ y := by
  let L := P.liftGraph y (fun _ => 0)
  have h : A.RegularAt B L (D.π y) := P.regular hy analyticAt_const
  refine ⟨L,P.hit hy rfl,(left_inverse_iff h).mpr ⟨D.π,D.reg _,?_⟩,?_⟩
  · filter_upwards [P.V.isOpen.mem_nhds hy] with z hz using D.proj (P.inside hz) _
  filter_upwards [P.V.isOpen.mem_nhds hy] with z hz he
  have ht : D.π (L z) ∈ D.U P.i := by
    unfold L liftGraph
    rw [D.proj (P.inside hz)]
    exact P.inside hz
  rw [p.local_value ht,p.local_value (P.inside hy)]
  unfold L
  rw [P.formula hy hz,he,sub_self,map_zero,add_zero,add_zero]

end Patch

theorem max_dimension (p : Gauge D) {u : Y → WithBot ℝ}
    (hs : B.StrictPshAt u y) (hf : u y ≠ ⊥)
    (hm : ∀ z, p.ψ z = p.ψ y → u z ≤ u y) :
    (A.chart (D.π y)).dim ≤ 1 := by
  obtain ⟨P,hp⟩ := p.patches (D.π y)
  obtain ⟨L,e,hL,k⟩ := P.slice hp
  apply strict_bound (P.good _ hp) (u := u ∘ L)
    ((show B.StrictPshAt u (L (D.π y)) by rwa [e]).comp hL)
  · rwa [comp_apply,e]
  filter_upwards [k] with z hz ht
  rw [comp_apply,comp_apply,e]
  exact hm _ (hz ht)

/-- A single finite value on a compact level is enough. -/
theorem all_bottom [T2Space X] [CompactSpace X] (p : Gauge D)
    (h : A.Pure n) (hn : 2 ≤ n) {u : Y → WithBot ℝ}
    (hu : B.StrictPshOn u univ) (z : Y) : u z = ⊥ := by
  by_contra hf
  have hc := p.compact_level (p.ψ z)
  obtain ⟨y,hy,hm⟩ := (hu.psh.upper.mono (subset_univ _)).exists_isMaxOn ⟨z,rfl⟩ hc
  have he : u y ≠ ⊥ := ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr hf).trans_le (hm (by rfl)))
  have h' := p.max_dimension (hu y trivial) he (fun _ e => hm (e.trans hy))
  change A.dim (D.π y) ≤ 1 at h'
  rw [h] at h'
  omega

end Gauge

/-- ANNS V.4.10(iii), dim M ≥ 2. The obstruction is independent of the
translation class. In particular it applies to every real-valued function. -/
theorem theorem_4_10_iii_high [T2Space X] [CompactSpace X] [Nonempty X]
    {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler) (hn : 2 ≤ n)
    (D : Bundle A B J) : ¬ ∃ f : Y → ℝ, B.StrictPshOn (Plurisubharmonic.Plane.ofReal f) univ := by
  rintro ⟨f,hf⟩
  obtain ⟨p⟩ := D.gauge g hg
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact WithBot.coe_ne_bot (p.all_bottom b hn hf (p.center x))

end
end ANNS.ChapterV.Affine
