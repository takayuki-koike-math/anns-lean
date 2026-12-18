module

public import Oka.NormalizeRegular
public import Oka.RegularCoordinates

/-! At a regular point there are holomorphic coordinates and a local holomorphic inverse on a full neighbourhood in a vector space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
open scoped ENat
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {p : X} {U : Opens X}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {u : X → V} {v : V → X} {a : V}
variable {π : V → W} {σ : W → V}

theorem straightening [FiniteDimensional ℂ V] (h : a ∈ Third.smooth Z) :
    ∃ (r : ℕ) (π : V → Fin r → ℂ) (σ : (Fin r → ℂ) → V),
      AnalyticAt ℂ π a ∧ AnalyticAt ℂ σ (π a) ∧
      (∀ᶠ z in 𝓝 a, z ∈ Z → σ (π z) = z) ∧
      ∀ᶠ y in 𝓝 (π a), σ y ∈ Z ∧ π (σ y) = y := by
  obtain ⟨e,L,hp,h0,he,hi,hz⟩ := Third.coordinatePlaneAt_of_smooth h
  obtain ⟨K,hK⟩ := L.exists_isCompl
  let b := (Module.finBasis ℂ L).equivFun.toContinuousLinearEquiv
  let P : V →L[ℂ] L := (L.projectionOnto K hK).toContinuousLinearMap
  let π := b ∘ P ∘ e
  let i := L.subtypeL ∘ b.symm
  let σ := e.symm ∘ i
  have t : π a = 0 := by simp [π,h0]
  have t' : e.symm 0 = a := h0 ▸ e.left_inv hp
  have u : AnalyticAt ℂ i (π a) := (L.subtypeL.analyticAt _).comp (b.symm.analyticAt _)
  have v : i (π a) = 0 := by simp [i,t]
  have w : AnalyticAt ℂ σ (π a) := hi.comp_of_eq u v
  refine ⟨_,π,σ,(b.analyticAt _).comp ((P.analyticAt _).comp he),w,?_,?_⟩
  · filter_upwards [hz,e.open_source.mem_nhds hp] with z d l k
    have f : (P (e z) : V) = e z := Submodule.projection_apply_of_mem_left hK (d.mp k)
    change e.symm ((b.symm (b (P (e z))) : L) : V) = z
    rw [b.symm_apply_apply,f,e.left_inv l]
  have r : σ (π a) = a := by rw [show σ (π a) = e.symm (i (π a)) from rfl,v,t']
  have m : i (π a) ∈ e.target := by rw [v,← h0]; exact e.map_source hp
  have j := w.continuousAt.tendsto
  rw [r] at j
  filter_upwards [j.eventually hz,u.continuousAt.eventually (e.open_target.mem_nhds m)]
    with y d l
  have p : e (σ y) = i y := e.right_inv l
  refine ⟨d.mpr (p ▸ (b.symm y).property),?_⟩
  change b (P (e (σ y))) = y
  rw [p,show P (i y) = b.symm y from Submodule.projectionOnto_apply_left hK _,b.apply_symm_apply]
end Oka.Grauert.Normalize
