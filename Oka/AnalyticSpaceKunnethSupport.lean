module

public import Oka.AnalyticSpaceKunnethExterior
public import Oka.AnalyticSpaceTensorSupport

/-! The support of an external tensor product is the fibre product of the supports. Properness on both supports and compactness pass to external products. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange LeraySplitting


namespace Kunneth
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} Z.R}
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (n : Coherent Z.R N)

theorem support (j : W ⟶ X) (g : W ⟶ Z) (m : Coherent X.R M) (n : Coherent Z.R N) :
    moduleSupport (exterior j g M N) =
      (j.base ⁻¹' moduleSupport M) ∩ (g.base ⁻¹' moduleSupport N) := by
  unfold exterior
  rw [Tensor.support (coherent_pull j m) (coherent_pull g n),
    support_pull j m.1,support_pull g n.1]

include sq h m n

theorem proper_second : ProperSupport g.base (exterior j g M N) := by
  apply (proper_module sq h).mono
  rw [support j g m n,support_pull j m.1]
  exact Set.inter_subset_left

theorem proper_product (l : ProperSupport k.base N) :
    ProperSupport (g ≫ k).base (exterior j g M N) := by
  apply properSupport_iff.mpr
  intro K c
  have e := (proper_module sq h).compact (l.compact c)
  rw [support j g m n,Set.inter_assoc,← support_pull j m.1]
  rw [Set.preimage_inter] at e
  exact e

theorem image_coherent (l : ProperSupport k.base N) (r : ℕ) :
    Coherent Y.R ((image (g ≫ k) r).obj (exterior j g M N)) :=
  on_support _ (proper_product sq h m n l) (coherent j g m n) r

omit sq h in
theorem compact (t : IsProduct j g)
    (a : IsCompact (moduleSupport M)) (b : IsCompact (moduleSupport N)) :
    IsCompact (moduleSupport (exterior j g M N)) := by
  have e := (proper_module t (properSupport_of_compact _ a)).compact b
  rw [support j g m n,← support_pull j m.1]
  exact e
end Kunneth
end Oka.Grauert.AnalyticSpace
