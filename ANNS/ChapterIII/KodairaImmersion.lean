module

public import ANNS.ChapterIII.KodairaRatios
public import ANNS.ChapterIII.KodairaPullLine

/-! # ANNS III.2.136. Injectivity of the differential from the first jet of global sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open ProjectiveAtlas
variable {L} (σ : H (n+1) →ₗ[ℂ] Global L) {F : X → Space n}

namespace Defines

variable {σ} (h : Defines σ F)

include h

theorem nonzero {i : Fin (n+1)} (hi : F x ∈ Tautological.window (pivot i))
    (e : L.data.Frame T) (hx : x ∈ T) : vectorIn σ e x i ≠ 0 := by
  rw [h.formula e hx] at hi
  exact (mem_chartDomain_mk (lead (pivot i)) _ _).mp hi

theorem factor {i : Fin (n+1)} (hi : F x ∈ Tautological.window (pivot i))
    (e : L.data.Frame T) (hx : x ∈ T) (w : H (n+1)) :
    evalFrame L e x (σ w) = vectorIn σ e x i * ratio i w (F x) := by
  have hn := h.nonzero hi e hx
  rw [h.formula e hx,ratio_mk,vector_pair,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem vanishes (v : H (A.chart x).dim)
    (hv : (A.chart x).deriv ((ProjectiveAtlas.standard n).chart (F x)) F x v = 0)
    (e : L.data.Frame T) (hx : x ∈ T) (w : H (n+1)) (hz : evalFrame L e x (σ w) = 0) :
    deriv ((fun z => evalFrame L e z (σ w)) ∘ (tangentCurve A x v).fn) 0 = 0 := by
  obtain ⟨i,hi⟩ := covers (F x)
  have hi' : F x ∈ Tautological.window (pivot i) := hi.1
  have hk := vanishing_along (h.regular x) v hv (ratio_good hi' w)
  let c := tangentCurve A x v
  have he : ((fun z => evalFrame L e z (σ w)) ∘ c.fn) =ᶠ[𝓝 (0:ℂ)]
      (fun t => vectorIn σ e (c.fn t) i) * ((ratio i w ∘ F) ∘ c.fn) := by
    have hc := c.continuous.tendsto
    rw [c.zero] at hc
    filter_upwards [c.near hx,(h.regular x).1.tendsto.comp hc |>.eventually
      ((Tautological.window (pivot i)).isOpen.eventually_mem hi')] with t ht hi
    exact h.factor hi e ht w
  have h₀ : ((ratio i w ∘ F) ∘ c.fn) 0 = 0 := by
    rw [Function.comp_apply,Function.comp_apply,c.zero]
    exact (mul_eq_zero.mp ((h.factor hi' e hx w).symm.trans hz)).resolve_left (h.nonzero hi' e hx)
  have hd := (c.good _ (good_pi.mp (vector_good σ e hx) i)).differentiableAt.hasDerivAt
  have ha := he.deriv_eq.trans (hd.mul hk).deriv
  rw [h₀,mul_zero,mul_zero,add_zero] at ha
  exact ha

theorem immersion (hint : Interpolates L) (hs : Surjective σ) :
    A.Immersion (ProjectiveAtlas.standard n) F := by
  intro z
  refine ⟨h.regular z,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨j,hj⟩ := L.data.cover z
  let e := L.data.localFrame j
  funext i
  obtain ⟨s,h₀,hd⟩ := prescribe_direction v hint e hj i
  obtain ⟨w,rfl⟩ := hs s
  exact hd.symm.trans (h.vanishes v hv e hj w h₀)

theorem embedding [CompactSpace X] (hint : Interpolates L) (hs : Surjective σ) :
    A.Embedding (ProjectiveAtlas.standard n) F :=
  ⟨h.immersion hint hs,h.embedding_top hint hs⟩

end Defines

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
