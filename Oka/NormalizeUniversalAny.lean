module

public import Oka.NormalizeCompareInverse
public import Oka.ClosedComposition

/-! The lifting property for every normalization over the given reduced space. -/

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

namespace IsNormalization

theorem inverse_projection : SteinFactor.hom h.homeo.symm ≫ j = projection A := by
  ext w
  exact (h.compare_base _).symm.trans
    (congrArg Branch.base (show h.compare (h.homeo.symm w) = w from h.homeo.apply_symm_apply w))

include h in
theorem factorization (c : Atlas C) (n : Normal C) (v : Grauert.Map C A k)
    (d : Dense (normalPart A k)) :
    ∃! i : TopCat.of T' ⟶ TopCat.of Y, i ≫ j = k ∧ Nonempty (Grauert.Map C B i) := by
  let l := factor h.target c v d n
  have e : l ≫ projection A = k := factor_projection h.target c v d n
  refine ⟨l ≫ SteinFactor.hom h.homeo.symm,
    ⟨by rw [Category.assoc,h.inverse_projection,e],
      ⟨(factorMap h.target c v d n).comp h.inverse⟩⟩,?_⟩
  intro i hi
  have t : i ≫ h.compare = l := factor_unique h.target c v d n (by
    rw [Category.assoc,h.compare_projection,hi.1])
  ext x
  exact (h.homeo.eq_symm_apply).mpr (congrArg (fun a => a x) t)

end IsNormalization
end Oka.Grauert.Normalize
