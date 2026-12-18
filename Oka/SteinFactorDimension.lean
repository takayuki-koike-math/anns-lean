module

public import Oka.SteinFactorDerived
public import Oka.RelativeCohomologicalDimension

/-! Relative cohomological dimension is the maximum of the dimensions over the individual components, with value zero over an empty fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)
open ComplexStalk
variable (M : SheafOfModules.{0} A.R) (q : ℕ)


open CohomologicalDimension

include a b g hf

theorem bounds (p : Y) :
    relative M p a (properSupport_of_proper hf M) ≤ q ↔ ∀ z ∈ Fiber (δ f) p,
      relative M z a (properSupport_of_proper (proper_point a b g hf) M) ≤ q := by
  have := hausdorff a b g hf
  have := locally_compact a b g hf
  have := second_countable a b g hf
  rw [relative_le (liftReduced g) M q p a b]
  have e (z : Middle f) := relative_le (liftReduced (connectedMap a b g hf)) M q z a
    (atlas a b g hf) (properSupport_of_proper (proper_point a b g hf) M)
  constructor
  · intro H z hz
    apply (e z).mpr
    intro i hi N hs hc hN
    apply H i hi N hs hc
    change p ∈ moduleSupport (imageModule g i N)
    rw [support a b g hf]
    exact ⟨z,hN,hz⟩
  · intro H i hi N hs hc hN
    change p ∈ moduleSupport (imageModule g i N) at hN
    rw [support a b g hf] at hN
    obtain ⟨z,hz,hp⟩ := hN
    exact (e z).mp (H z hp) i hi N hs hc hz

theorem dimension (p : Y) :
    relative M p a (properSupport_of_proper hf M) =
      ((finite_out a b g hf).finite p).toFinset.sup
        (fun z => relative M z a (properSupport_of_proper (proper_point a b g hf) M)) := by
  apply le_antisymm
  · apply (bounds a b g hf M _ p).mpr
    intro z hz
    exact Finset.le_sup (f := fun z => relative M z a
      (properSupport_of_proper (proper_point a b g hf) M)) (by simpa using hz)
  · apply Finset.sup_le
    intro z hz
    exact (bounds a b g hf M _ p).mp le_rfl z (by simpa using hz)
end Oka.Grauert.SteinFactor
