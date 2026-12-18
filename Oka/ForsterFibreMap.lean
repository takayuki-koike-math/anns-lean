module

public import Oka.ForsterTheorem
public import Oka.AnalyticDimensionLevels
public import Oka.JetInterpolationDiscrete

/-! Linear maps on the fibres of coherent sheaves and strict decrease after killing a nonzero fibre element. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]

abbrev fibre (M : SheafOfModules.{0} X.R) (x : X) := space X.T X.scalars M x

abbrev residue (M : SheafOfModules.{0} X.R) (x : X) := LocalRank.project X.T X.scalars M x

theorem fibre_finite (m : Coherent X.R M) (x : X) : FiniteDimensional ℂ (fibre M x) :=
  LocalRank.finite X.T X.scalars M x X.atlas (constants X) m.1

theorem maps_power (f : M ⟶ N) (x : X) (n : ℕ) :
    powers X.T X.scalars M x n ≤
      (powers X.T X.scalars N x n).comap (morph X.scalars x f) := by
  let _ := StalkRing.ring X.T x
  let _ := StalkModule.structureAt X.scalars M x
  let _ := StalkModule.structureAt X.scalars N x
  intro z h
  change z ∈ JetInterpolation.power X.T X.scalars M x n at h
  change morph X.scalars x f z ∈ JetInterpolation.power X.T X.scalars N x n
  refine Submodule.smul_induction_on (p := fun z => morph X.scalars x f z ∈
    JetInterpolation.power X.T X.scalars N x n) h ?_ ?_
  · intro r hr v _
    change morph X.scalars x f (StalkModule.act r v) ∈ _
    rw [StalkModule.act_natural]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro v w h k
    rw [map_add]
    exact Submodule.add_mem _ h k

def fibreMap (f : M ⟶ N) (x : X) : fibre M x →ₗ[ℂ] fibre N x :=
  (multiples X.T X.scalars M x).mapQ _ _ (maps_power f x 1)

theorem fibreMap_apply (f : M ⟶ N) (x : X) (t : G X.scalars M x) :
    fibreMap f x (residue M x t) = residue N x (morph X.scalars x f t) := rfl

theorem fibreMap_onto (f : M ⟶ N) [Epi f] (x : X) : Function.Surjective (fibreMap f x) := by
  intro t
  obtain ⟨v,rfl⟩ := (multiples X.T X.scalars N x).mkQ_surjective t
  obtain ⟨w,rfl⟩ := ComplexStalk.onto X.scalars x f v
  exact ⟨residue M x w,rfl⟩

theorem number_le (m : Coherent X.R M) (f : M ⟶ N) [Epi f] (x : X) :
    number N x ≤ number M x := by
  let _ := fibre_finite m x
  exact LinearMap.finrank_le_finrank_of_surjective (fibreMap_onto f x)

theorem number_lt (m : Coherent X.R M) (l : Coherent X.R N) (f : M ⟶ N) [Epi f]
    (v : fibre M x) (k : v ≠ 0) (z : fibreMap f x v = 0) : number N x < number M x := by
  let _ := fibre_finite m x
  let _ := fibre_finite l x
  apply lt_of_le_of_ne (number_le m f x)
  intro e
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr (fibreMap_onto f x)
  exact k (i (z.trans (map_zero _).symm))
end Oka.Grauert.Forster
