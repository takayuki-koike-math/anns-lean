module

public import ANNS.ChapterIII.GaugeModulus

/-! # ANNS III.2.130. Normalise a holomorphic primitive to a locally constant unitary primitive on the same cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

variable {ι : Type} {O : ι → Opens R.space} {c : Comparison.A (loc R) O 1}
    {b : Comparison.A (hol R) O 0}

theorem phase_add (s t : Phase R U) (p : U) :
    phase R (s + t) p = phase R s p * phase R t p := rfl

theorem edge_eq_of_vertices (a : Comparison.A (loc R) O 1) (f : ∀ i, Phase R (O i))
    (he : ∀ i j, ∀ {W : Opens R.space} (hi : W ≤ O i) (hj : W ≤ O j),
      res (loc R).obj hj (f j) = edge (loc R).obj O a i j hi hj + res (loc R).obj hi (f i)) :
    d (loc R) O 0 (vertices (loc R) f) = a := by
  funext t
  have e : t = ![t 0,t 1] := by funext i; fin_cases i <;> rfl
  suffices ∀ i j, coboundary (loc R).obj O 0 (vertices (loc R) f) ![i,j] = a ![i,j] by
    change coboundary (loc R).obj O 0 (vertices (loc R) f) t = a t
    rw [e]
    exact this _ _
  intro i j
  let T := meet O ![i,j]
  have hi : T ≤ O i := fun _ hx ↦ hx 0
  have hj : T ≤ O j := fun _ hx ↦ hx 1
  have hh := delta_zero (loc R).obj O (vertices (loc R) f) i j hi hj
  rw [point_vertices,point_vertices,sub_eq_iff_eq_add.mpr (he i j hi hj)] at hh
  unfold edge part at hh
  exact (res_id _ (coboundary (loc R).obj O 0 (vertices (loc R) f) ![i,j])).symm.trans
    (hh.trans (res_id _ (a ![i,j])))

theorem lift_coboundary [CompactSpace R.space] (a : IsComplexSpace R) (ho : iSup O = ⊤)
    (hb : d (hol R) O 0 b = cm O (inclusion R) 1 c) :
    ∃ f : Comparison.A (loc R) O 0, d (loc R) O 0 f = c := by
  have hc := gauge_constant (h := a) ho hb
  let f := fun i ↦ normalized R (gauge R b i) (hc i)
  refine ⟨vertices (loc R) f,edge_eq_of_vertices c f ?_⟩
  intro i j W hi hj
  apply phase_ext
  intro p
  rw [phase_add]
  change phase R (f j) ⟨p,hj p.property⟩ =
    phase R _ p * phase R (f i) ⟨p,hi p.property⟩
  unfold f
  rw [normalized_value,normalized_value,gauge_norm hb i j p.val (hi p.property) (hj p.property),
    gauge_relation hb i j hi hj p,mul_div_assoc]

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
