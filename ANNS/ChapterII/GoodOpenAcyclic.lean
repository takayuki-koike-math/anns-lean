module

public import ANNS.ChapterII.GoodOpenConstant

/-! # ANNS II.3.81. Acyclicity on open intersections and the Leray condition. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace TopologicalComparison

open Comparison Comparison.Trace CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 950000

variable (V : Opens X) (G : Type u) [AddCommGroup G]

def comparison_on_open [T2Space (TopCat.of (V : Set X))]
    [ParacompactSpace (TopCat.of (V : Set X))] {F : AbSheaf X}
    {B : AbSheaf (TopCat.of (V : Set X))}
    (e : B ≅ Trace.inv V F) (n : ℕ) :
    Along.ambient F V n ≃+ Hs B n := by
  let i := (Sheaf.functorH.{u} (Opens.grothendieckTopology (TopCat.of (V : Set X))) n).mapIso e.symm
  exact (AddEquiv.ofBijective _ (Along.theta_bijective V F n)).trans
    (AddEquiv.ofBijective i.hom.hom ((ConcreteCategory.isIso_iff_bijective i.hom).mp inferInstance))

/-- On an open subspace the Ext group with the ambient open as argument
is the cohomology of its own sheaf of locally constant functions. -/
def openCohomology [T2Space (TopCat.of (V : Set X))]
    [ParacompactSpace (TopCat.of (V : Set X))] (n : ℕ) :
    Along.ambient (GX X G) V n ≃+ Hs (GX (TopCat.of (V : Set X)) G) n :=
  comparison_on_open V (openIso V G) n

theorem constant_open_positive [T2Space (TopCat.of (V : Set X))]
    [ParacompactSpace (TopCat.of (V : Set X))]
    [ContractibleSpace (TopCat.of (V : Set X))]
    (h : GoodRefinements (TopCat.of (V : Set X))) {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (Sheaf.H'.{u} (GX X G) n V) := by
  have := sheaf_positive h G hn
  exact (openCohomology V G n).injective.subsingleton

variable {U : ι → Opens X}

theorem Good.contractible_meet (h : Good U) (q : ℕ) (t : Fin (q+1) → ι)
    (ht : (meet U t : Set X).Nonempty) :
    ContractibleSpace (TopCat.of ((meet U t : Opens X) : Set X)) := by
  change ContractibleSpace (meet U t : Set X)
  have e : (meet U t : Set X) = ⋂ i, sets U (t i) := by ext x; simp [meet,sets]
  rw [e] at ht ⊢
  exact h q t ht

theorem leray_of_goodRefinements (hu : iSup U = ⊤) (h : Good U)
    (hr : ∀ (q : ℕ) (t : Fin (q+1) → ι), (meet U t : Set X).Nonempty →
      T2Space (TopCat.of ((meet U t : Opens X) : Set X)) ∧
      ParacompactSpace (TopCat.of ((meet U t : Opens X) : Set X)) ∧
      GoodRefinements (TopCat.of ((meet U t : Opens X) : Set X))) :
    Leray (GX X G) U := by
  refine ⟨hu,?_⟩
  intro q t ht n hn
  obtain ⟨ht2,hp,hr'⟩ := hr q t ht
  have := h.contractible_meet q t ht
  exact constant_open_positive (meet U t) G hr' hn.ne'

end TopologicalComparison

end OrderedCech

end ANNS.ChapterII
