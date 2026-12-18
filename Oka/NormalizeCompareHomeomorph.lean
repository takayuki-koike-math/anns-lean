module

public import Oka.NormalizeCompare

/-! The comparison is a proper bijection, by separating different points of each fibre with their weak values. -/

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

namespace IsNormalization

theorem compare_proper : IsProperMap h.compare := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨h.compare.hom.continuous,?_⟩
  intro K hk
  apply (h.proper.isCompact_preimage (hk.image (continuous_base A))).of_isClosed_subset
    (hk.isClosed.preimage h.compare.hom.continuous)
  exact fun y hy => ⟨h.compare y,hy,h.compare_base y⟩

theorem compare_surjective : Function.Surjective h.compare := by
  have i : main A ⊆ range h.compare := by
    intro w hw
    obtain ⟨q,e⟩ := h.onto w.base
    exact ⟨q,(w.unique_regular ((h.compare_base q).trans e).symm hw).symm⟩
  have c : IsClosed (range h.compare) := by
    rw [← image_univ]
    exact h.compare_proper.isClosedMap _ isClosed_univ
  exact fun w => closure_minimal i c (main_dense h.target w)

theorem compare_injective [T2Space Y] : Function.Injective h.compare := by
  intro q y e
  by_contra hn
  have k : j y = j q := (h.compare_base y).symm.trans ((congrArg Branch.base e.symm).trans
    (h.compare_base q))
  obtain ⟨r,t,g,z⟩ := h.isolate (q := q) hol_one
  have hy : ∀ x, j x = j y → Hol B x r := fun x hx => g x (hx.trans k)
  exact one_ne_zero ((show (1 : ℂ) = r q from t.self_of_nhds).trans
    ((h.compare_val g).symm.trans ((congrArg (fun w => w.val (r ∘ h.choose)) e).trans
      ((h.compare_val hy).trans (z y k (Ne.symm hn))))))

def homeo [T2Space Y] : Y ≃ₜ Branch A :=
  (Equiv.ofBijective h.compare ⟨h.compare_injective,h.compare_surjective⟩).toHomeomorphOfContinuousClosed
    h.compare.hom.continuous h.compare_proper.isClosedMap

end IsNormalization
end Oka.Grauert.Normalize
