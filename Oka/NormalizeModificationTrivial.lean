module

public import Oka.NormalizeFiniteModification
public import Oka.NormalizeModificationIso

/-! A finite modification onto a normal space is an isomorphism even if the source was not assumed normal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

variable (n : Normal A) (k : ∀ x, (Fiber j x).Finite)
include h n k

theorem bijective : Function.Bijective j :=
  ⟨fun y _ e => h.injective_at (n (j y)) (k (j y)) rfl e.symm,h.onto⟩

def equivalence : Y ≃ₜ X :=
  (Equiv.ofBijective j (h.bijective n k)).toHomeomorphOfContinuousClosed
    h.proper.continuous h.proper.isClosedMap

theorem trivial : Chart B A (h.equivalence n k) := by
  let l := h.equivalence n k
  have := h.structure_iso n
  have e : j ≫ SteinFactor.hom l.symm = 𝟙 _ := by ext1 y; exact l.symm_apply_apply y
  have v : Grauert.Map B B (j ≫ SteinFactor.hom l.symm) := by
    rw [e]
    exact Grauert.Map.id _
  exact SteinFactor.biholomorphic (e := l) u
    ((SteinFactor.full_of_iso u h.onto).descend _ v)

end IsModification
end Oka.Grauert.Normalize
