module

public import Oka.FibreDimensionDenseSingle
public import Oka.AnalyticDimensionMaximalAt

/-! Generic finiteness is imposed on the source, and allows reducible spaces and unbounded dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

/-- The points lying over finite fibres are dense in the source set. -/
def GenericallyFinite (f : X ⟶ Y) (E : Set X) : Prop :=
  closure (E ∩ f.base ⁻¹' {y | (E ∩ Fiber f.base y).Finite}) = E

theorem GenericallyFinite.of_dense (a : AnalyticSubset X.A E)
    (g : closure (E ∩ f.base ⁻¹' D) = E) (l : ∀ y ∈ D, (E ∩ Fiber f.base y).Finite) :
    GenericallyFinite f E :=
  Subset.antisymm (closure_minimal inter_subset_left a.closed)
    (g.symm.subset.trans (_root_.closure_mono fun _ h => ⟨h.1,l _ h.2⟩))

variable (a : AnalyticSubset X.A E) (h : IsProperMap (fun x : E => f.base x.val))
include a h

theorem GenericallyFinite.iff_one (r : Irreducible X.A E) :
    GenericallyFinite f E ↔ ∃ y ∈ f.base '' E, (E ∩ Fiber f.base y).Finite := by
  constructor
  · intro b
    obtain ⟨x,hx⟩ := r.1
    have t : x ∈ closure (E ∩ f.base ⁻¹' {y | (E ∩ Fiber f.base y).Finite}) :=
      (show closure _ = E from b).symm ▸ hx
    obtain ⟨z,_,hz,l⟩ := mem_closure_iff.mp t univ isOpen_univ (mem_univ x)
    exact ⟨_,mem_image_of_mem f.base hz,l⟩
  rintro ⟨y,⟨x,hx,rfl⟩,k⟩
  have l := r.dense X.atlas a (analytic_preimage f.hol (jumpOn_analytic f a h 1))
    (fun i => (finite_over_iff a h _).mp k (i hx))
  simp only [GenericallyFinite,finite_over_iff a h]
  exact l

theorem GenericallyFinite.dense_diff (b : GenericallyFinite f E) (l : 0 < q) :
    closure (E \ (E ∩ f.base ⁻¹' jumpOn f E q)) = E := by
  refine Subset.antisymm (closure_minimal sdiff_subset a.closed) ?_
  have u : E ⊆ closure (E ∩ f.base ⁻¹' {y | (E ∩ Fiber f.base y).Finite}) :=
    (show closure _ = E from b).symm.subset
  exact u.trans (_root_.closure_mono fun _ w =>
    ⟨w.1,fun k => (finite_over_iff a h _).mp w.2 (jump_mono f E l k.2)⟩)
end Oka.Grauert.AnalyticSpace.FibreDimension
