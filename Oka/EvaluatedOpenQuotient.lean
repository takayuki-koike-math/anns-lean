module

public import Oka.EvaluatedFunctions

/-! Identification of a local quotient with an open subset of the ambient quotient on a saturated domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {L K X W : Type} [TopologicalSpace L] [TopologicalSpace K]
variable [TopologicalSpace X] [TopologicalSpace W]
variable {a : TopCat.of L ⟶ TopCat.of X} {q : TopCat.of L ⟶ TopCat.of K}
variable {p : TopCat.of X ⟶ TopCat.of W} {j : TopCat.of K ⟶ TopCat.of W}

theorem open_quotient (u : Topology.IsOpenEmbedding a)
    (v : Topology.IsQuotientMap p) (b : Topology.IsQuotientMap q)
    (sat : ∀ x z, p (a x) = p z → z ∈ range a)
    (e : ∀ x y, q x = q y ↔ p (a x) = p (a y)) :
    ∃ j : TopCat.of K ⟶ TopCat.of W, Topology.IsOpenEmbedding j ∧ q ≫ j = a ≫ p ∧
      ∀ z, p z ∈ range j → z ∈ range a := by
  choose r hr using b.surjective
  let i : K → W := fun z => p (a (r z))
  have d (x : L) : i (q x) = p (a x) := (e _ _).mp (hr _)
  have c : Continuous i := b.continuous_iff.mpr (by
    rw [show i ∘ q = p ∘ a from funext d]
    exact v.continuous.comp u.continuous)
  have inj : Function.Injective i := by
    intro x y k
    exact (hr x).symm.trans (((e _ _).mpr k).trans (hr y))
  have opn : IsOpenMap i := by
    intro U h
    apply v.isCoinducing.isOpen_preimage.mp
    have w : p ⁻¹' (i '' U) = a '' (q ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨x,hx,t⟩
        obtain ⟨y,rfl⟩ := sat (r x) z t
        have k : x = q y := inj (t.trans (d y).symm)
        exact ⟨y,show q y ∈ U by rw [← k]; exact hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨q x,hx,d x⟩
    rw [w]
    exact u.isOpenMap _ (h.preimage b.continuous)
  refine ⟨TopCat.ofHom ⟨i,c⟩,Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨c,inj,opn⟩,?_,?_⟩
  · ext1 x
    exact d x
  · rintro z ⟨x,hx⟩
    exact sat (r x) z hx
end Oka.Grauert.Evaluated
