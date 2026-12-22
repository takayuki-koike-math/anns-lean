module

public import ANNS.ChapterIII.WeierstrassComplexGlobal

/-! # The nested conclusion for an arbitrary coherent closed complex subspace -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

open ANNS.ChapterII.Ringed

theorem theorem_2_55_closed_space {R : LocRingSpC} {n m : ℕ}
    (h : IsComplexManifold R) (hn : PureDim R n) (J : DefiningIdeal R) (hj : J.IsCoherent)
    {A : Set J.base} (ha : AnalyticSubset J.object A)
    {B : Fin m → Set (vanishing J.object A).base}
    (hb : ∀ j, AnalyticSubset (vanishing J.object A).object (B j)) :
    Triangulates A (fun j => (vanishing J.object A).j '' B j) := by
  have hc := J.closed_space (example_2_31_i h) hj.1
  let _ : T2Space J.base := hc.hausdorff
  let S : Option (Fin m) → Set J.base := fun i =>
    Option.elim i A (fun j => (vanishing J.object A).j '' B j)
  have hs (i) : AnalyticSubset J.object (S i) := by
    cases i with
    | none => exact ha
    | some j => exact IdealComparison.image_analytic _ _ (finite_vanishing hc ha) (hb j)
  obtain ⟨_,T,ht⟩ := closed_complex_cells h hn J hj hs
  refine (ht none).triangulates (fun j => ht (some j)) ?_
  rintro j _ ⟨z,_,rfl⟩
  exact (support_vanishing ha).le z.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
