module

public import ANNS.ChapterIII.HomologyImage

/-! # Naturality of the connecting homomorphism for nested pairs of subcomplexes -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology
namespace ANNS.ChapterIII.FiniteHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Simplicial

variable {S : SSet.{0}} {A B A' B' L : S.Subcomplex}

abbrev induced (h : A ≤ B) (q : ℕ) := homologyMap (incl coeff.{0} h) q

theorem inc_comp (h : A ≤ B) (k : B ≤ L) :
    incl coeff.{0} h ≫ incl coeff.{0} k = incl coeff.{0} (h.trans k) := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [comp_f,← Category.assoc,inj_incl]

theorem induced_comp (h : A ≤ B) (k : B ≤ L) (q : ℕ) :
    induced h q ≫ induced k q = induced (h.trans k) q := by
  rw [induced,induced,← homologyMap_comp,inc_comp]

def nest (a : A ≤ A') (b : B ≤ B') :
    sequence coeff.{0} A B ⟶ sequence coeff.{0} A' B' where
  τ₁ := incl _ (inf_le_inf a b)
  τ₂ := biprod.map (incl _ a) (incl _ b)
  τ₃ := incl _ (sup_le_sup a b)
  comm₁₂ := by
    apply biprod.hom_ext
    · simp [CommSq.shortComplex,fstIn,inc_comp]
    · simp [CommSq.shortComplex,sndIn,inc_comp]
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp [CommSq.shortComplex,fstOut,inc_comp]
    · simp [CommSq.shortComplex,sndOut,inc_comp]

theorem connecting (a : A ≤ A') (b : B ≤ B') (n : ℕ) :
    connect coeff.{0} A B n ≫ induced (inf_le_inf a b) n =
      induced (sup_le_sup a b) (n+1) ≫ connect coeff.{0} A' B' n :=
  HomologySequence.δ_naturality (nest a b) (shortExact _ _ _) (shortExact _ _ _) (n+1) n rfl

end ANNS.ChapterIII.FiniteHomology
