module

public import Oka.NormalizeUniversalAny

/-! The unique biholomorphism over the base between any two normalizations. -/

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
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j} (h : IsNormalization u)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] {T' : Type} [TopologicalSpace T'] {C : Functions T'}
variable {k : TopCat.of T' ⟶ TopCat.of X} {v' : Grauert.Map C A k}

variable [T2Space T'] (t : IsNormalization v')

namespace IsNormalization

/-- Canonical comparison between two arbitrary normalizations. -/
def change : Y ≃ₜ T' := h.homeo.trans t.homeo.symm

theorem change_projection : SteinFactor.hom (h.change t) ≫ k = j := by
  change (h.compare ≫ SteinFactor.hom t.homeo.symm) ≫ k = j
  rw [Category.assoc,t.inverse_projection,h.compare_projection]

theorem change_chart : Chart B C (h.change t) :=
  SteinFactor.biholomorphic (e := h.change t) (h.compareMap.comp t.inverse)
    (t.compareMap.comp h.inverse)

theorem change_over (y : Y) : k (h.change t y) = j y :=
  congrArg (fun f => f y) (h.change_projection t)

theorem change_unique {e : Y → T'} (c : Continuous e) (he : ∀ y, k (e y) = j y) :
    e = h.change t := by
  have i (y : Y) (hy : y ∈ j ⁻¹' reg A) : e y = h.change t y :=
    t.injective ((he y).trans (h.change_over t y).symm) (by rw [he]; exact hy)
  funext y
  exact closure_minimal (fun x hx => i x hx)
    (isClosed_eq c (h.change t).continuous) (h.dense y)

include h t in
theorem uniqueness :
    ∃! e : Y ≃ₜ T', Chart B C e ∧ ∀ y, k (e y) = j y := by
  refine ⟨h.change t,⟨h.change_chart t,h.change_over t⟩,?_⟩
  intro e he
  exact Homeomorph.ext fun y => congrFun (h.change_unique t e.continuous he.2) y

end IsNormalization
end Oka.Grauert.Normalize
