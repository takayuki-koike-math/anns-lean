module

public import Oka.AnnihilatorStalk
public import Oka.ComplexStalkQuotient

/-! Scalar membership in the annihilator of a cokernel tested by image membership in stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkAnnihilator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk StalkModule StalkRing Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I J : Type} [Fintype I] [Fintype J]
variable {M N : SheafOfModules.{0} S}
variable {B : Functions Y} (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)

theorem coker_iff (v : M ⟶ N) (r : stalk S p) :
    r ∈ atPoint c (cokernel v) p ↔
      ∀ z : G c N p, ∃ y, morph c p v y = act r z := by
  rw [mem_iff]
  constructor
  · intro t z
    change act r z ∈ LinearMap.range (morph c p v)
    rw [ComplexStalk.range,LinearMap.mem_ker,act_natural]
    exact t _
  intro h x
  obtain ⟨z,rfl⟩ := ComplexStalk.onto c p (cokernel.π v) x
  obtain ⟨y,hy⟩ := h z
  rw [← act_natural,← hy]
  exact ComplexStalk.zero_morph c (cokernel.condition v) y
end Oka.Grauert.StalkAnnihilator
