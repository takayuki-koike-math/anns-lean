module

public import ANNS.ChapterIII.LineCechPull

/-! # ANNS III.2.25. An ordered 1-cocycle on two opens is determined by the single 1-to-0 entry -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle.Line

open OrderedCech OrderedCech.Comparison GeometricDescent
open ANNS.ChapterII.Ringed.InternalHom (space)
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {ι : Type} {U : ι → Opens X}

variable {W : Fin 2 → Opens X} {F : AbSheaf X}

theorem edge_detect (a : Comparison.A F W 1) (ha : d F W 1 a = 0)
    (h : a ![1,0] = 0) : a = 0 := by
  have he (i j : Fin 2) {T : Opens X} (hi : T ≤ W i) (hj : T ≤ W j) :
      edge F.obj W a i j hi hj = 0 := by
    have hu {T : Opens X} (hi : T ≤ W 1) (hj : T ≤ W 0) :
        edge F.obj W a 1 0 hi hj = 0 := by
      unfold edge part
      rw [h,map_zero]
    by_cases ht : i = j
    · subst j
      exact (cocycle_edges F.obj W a ha i i i hi hi hi).1
    have ht' : ∀ i j : Fin 2, i ≠ j → (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by decide
    rcases ht' i j ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hu hi hj
    · rw [(cocycle_edges F.obj W a ha 1 0 1 hj hi hj).2.1,hu hj hi,neg_zero]
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  have e := he i j (T := meet W ![i,j]) (fun _ hx ↦ hx 0) (fun _ hx ↦ hx 1)
  unfold edge part at e
  rw [res_id] at e
  exact e

theorem same_class (a b : Comparison.A F W 1) (ha : d F W 1 a = 0) (hb : d F W 1 b = 0)
    (t : Comparison.A F W 0) (h : (d F W 0 t) ![1,0] = a ![1,0] - b ![1,0]) :
    Comparison.cl a ha = Comparison.cl b hb := by
  refine (cl_change ha hb).mpr ⟨t,sub_eq_zero.mp (edge_detect _ ?_ ?_)⟩
  · rw [map_sub,map_sub,ha,hb,coboundary_sq,sub_zero,sub_zero]
  · simp only [Pi.sub_apply,h,sub_self]

end HolBundle.Line

end ANNS.ChapterIII.ComplexGeometry
