module

public import ANNS.ChapterIII.KodairaEigen

/-! # ANNS III.2.136. Uniform lower bounds for continuous Hermitian matrices and curvature on compact sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


variable {Z : Type} [TopologicalSpace Z]

theorem bounded_below [CompactSpace Z] (f : Z → Fin n → ℝ)
    (hf : ∀ i, Continuous (fun z => f z i)) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ z i,-C ≤ f z i := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi hf : Continuous f).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun z i => ?_⟩
  apply (abs_le.mp ?_).1
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f z) i).trans ((hC z trivial).trans (le_max_left _ _))

theorem compact_lower {K : Set Z} (hK : IsCompact K) {g r : Z → OneOne.Mat n}
    (hg : ContinuousOn g K) (hr : ContinuousOn r K)
    (hp : ∀ z ∈ K,(g z).PosDef) (hh : ∀ z ∈ K,(r z).IsHermitian) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ z ∈ K, Lower (g z) (r z) C := by
  let _ := isCompact_iff_compactSpace.mp hK
  obtain ⟨C,hC,h⟩ := bounded_below (fun z : K => eigen (hp _ z.property) (hh _ z.property))
    (continuous_eigen (continuousOn_iff_continuous_domRestrict.mp hg)
      (continuousOn_iff_continuous_domRestrict.mp hr) (fun z => hp _ z.property)
      (fun z => hh _ z.property))
  exact ⟨C,hC,fun z hz => lower_of_eigen (hp z hz) (hh z hz) (h ⟨z,hz⟩)⟩

theorem curvature_bound [CompactSpace X] (L : HolBundle.Object A 1) (h : L.data.Metric)
    {b : A.Pure n} (g : Fundamental.Metric b) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x, Lower (g.val x) (centralCurvature h b x) C := by
  obtain ⟨C,hC,he⟩ := bounded_below (eigenvalue g h) (continuous_eigenvalue g h)
  refine ⟨C,hC,fun x => ?_⟩
  let a := (Metric.center L.data b x).val
  let z := atCenter L.data b x
  rw [← center_base g L.data x]
  apply lower_of_eigen ((a.baseMetric g).pos z z.property) (curvature_hermitian h a z)
  intro i
  exact (he x i).trans_eq (eigenvalue_center g h x i)
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
