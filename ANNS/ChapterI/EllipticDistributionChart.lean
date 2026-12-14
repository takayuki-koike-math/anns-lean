module

public import ANNS.ChapterI.EllipticDistributionLocalization

/-! # A single smooth representative on the entire open set

Every test function is covered, including those crossing arbitrarily many regularity windows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

open TopologicalSpace
variable {Ω : Opens (Chart n)} {U K : Set (Chart n)}
    {T : Fin r → LocalDistribution Ω} {g : Fin r → Chart n → ℂ}


theorem distribution_chart (hU : IsOpen U) (hu : U ⊆ Ω)
    (h : ∀ x ∈ U,EllipticAt A x) (hA : SmoothCoefficients U A)
    (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U) (he : DistributionEquation U A T g) :
    ∃ b : Fin r → Chart n → ℂ,(∀ a,ContDiffOn ℝ ∞ (b a) U) ∧ IsRepresentative T b U := by
  classical
  choose V ho hx hv v hs hr using fun x : U ↦
    regular_distribution hU x.property hu (h _ x.property) hA hg he
  let b := fun a (y : Chart n) ↦ if hy : y ∈ U then v ⟨y,hy⟩ a y else 0
  have hb (x : U) (a) : EqOn (b a) (v x a) (V x) := by
    intro y hy
    have hy' := hv x hy
    let z : U := ⟨y,hy'⟩
    have he' := IsRepresentative.unique ((ho z).inter (ho x))
      (fun a ↦ (hs z a).contDiffOn) (fun a ↦ (hs x a).contDiffOn)
      ((hr z).mono inter_subset_left) ((hr x).mono inter_subset_right) a
    unfold b
    rw [dite_eq_left hy']
    exact he' ⟨hx z,hy⟩
  have hsm (a) : ContDiffOn ℝ ∞ (b a) U := by
    apply contDiffOn_of_locally_contDiffOn
    intro y hy
    let x : U := ⟨y,hy⟩
    exact ⟨V x,ho x,hx x,(hs x a).contDiffOn.congr (fun _ h ↦ hb x a h.2)⟩
  refine ⟨b,hsm,represents_of_local hu hsm ?_⟩
  intro y hy
  let x : U := ⟨y,hy⟩
  refine ⟨V x,ho x,hx x,hv x,?_⟩
  intro a f hf hc ht
  exact (hr x a f hf hc ht).trans (density_local (hb x a).symm ht)

end ANNS.EllipticLocal
