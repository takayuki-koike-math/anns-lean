module

public import Oka.ConstantFibreManifold
public import Oka.ManifoldBaseVanishing

/-! The nonconstant locus is analytic and has dense open complement. A local minimum suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ManifoldBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))
variable [T2Space X] [T2Space Y] [SecondCountableTopology D] [SecondCountableTopology U]
variable (q : ℕ) (p : U) (hf : IsProperMap f) (hM : Coherent _ M)
variable (hflat : ∀ x, FlatAt g M x)
include hf hM hflat

theorem nonconstant_analytic :
    AnalyticSubset (manifold (Fin n → ℂ) U)
      {y | ¬ ∀ᶠ z in 𝓝 y, h g M q z = h g M q y} := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.change_locus (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat
    (Atlas.coherent (manifold_atlas U)) (fun _ => Function.injective_id) q

theorem dense_constant :
    IsOpen {y | ∀ᶠ z in 𝓝 y, h g M q z = h g M q y} ∧
      Dense {y | ∀ᶠ z in 𝓝 y, h g M q z = h g M q y} := by
  refine ⟨isClosed_compl_iff.mp (nonconstant_analytic g M q hf hM hflat).closed,?_⟩
  obtain ⟨Z,_,hd,k⟩ := generic g M hf hM hflat
  refine hd.mono ?_
  intro y hy
  obtain ⟨V,hv,m,r,_,_,t⟩ := k y hy
  change ∀ᶠ z in 𝓝 y, h g M q z = h g M q y
  filter_upwards [V.isOpen.mem_nhds hv] with z hz
  exact (t z hz q).2.trans (t y hv q).2.symm

theorem minimum (e : ∀ᶠ y in 𝓝 p, h g M q p ≤ h g M q y) :
    LocalRank.FreeNear (manifoldImage g q M) p (h g M q p) ∧
      Function.Bijective (ManifoldBase.compare g M q p) := by
  apply (constant_iff g M q p hf hM hflat _).mp
  have ho := (jump g M q hf hM hflat (h g M q p + 1)).closed.isOpen_compl
  have hp : p ∈ {y | h g M q p + 1 ≤ h g M q y}ᶜ := Nat.not_succ_le_self _
  filter_upwards [ho.mem_nhds hp,e] with y hy he
  have t : ¬ h g M q p + 1 ≤ h g M q y := hy
  omega

theorem zero_rank (e : h g M q p = 0) :
    LocalRank.FreeNear (manifoldImage g q M) p 0 ∧
      Function.Bijective (ManifoldBase.compare g M q p) := by
  rw [← e]
  exact minimum g M q p hf hM hflat (Eventually.of_forall fun _ => e.le.trans (Nat.zero_le _))
end Oka.Grauert.ManifoldBase
