module

public import ANNSUeda.ChapterV.MetricRadius

/-! # ANNS V.4.6. Constructing a smooth metric radius using finitely many bump functions. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

variable [T2Space X]

theorem metric_radius_of_equations (hc : IsCompact Z) (D : ∀ p : Z,Equation Z p) :
    ∃ r : X → ℝ, MetricRadius Z r := by
  classical
  choose b _ hb using fun p : Z =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ × ℂ)) p.val).mem_iff.mp
      ((D p).isOpen.mem_nhds (D p).point_mem)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun p => support (⇑(b p)))
    (fun p => (b p).isOpen_support) (fun x hx => mem_iUnion.mpr
      ⟨⟨x,hx⟩,(b ⟨x,hx⟩).c_mem_support⟩)
  refine ⟨fun x => ∑ p ∈ t,b p x * radial (D p) x,fun p => ⟨D p⟩,?_⟩
  intro q E
  choose g hg using fun p : Z => local_coefficient (D p) E (b p) (hb p)
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht q.property)
  obtain ⟨hp,hq⟩ := mem_iUnion.mp hp
  refine ⟨fun x => ∑ j ∈ t,g j x,?_⟩
  filter_upwards [(eventually_all_finset t).mpr (fun i _ => hg i),
    (b p).isOpen_support.mem_nhds hq] with x h hpos
  refine ⟨contMDiffAt_finsetSum (fun i hi => (h i hi).1),
    Finset.sum_pos' (fun i hi => (h i hi).2.1)
      ⟨p,hp,(h p hp).2.2.1 (lt_of_le_of_ne (b p).nonneg (Ne.symm hpos))⟩,?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2.2.2

theorem metric_radius_of_cover (hc : IsCompact Z) (S : Cover Z J Ω) :
    ∃ r : X → ℝ, MetricRadius Z r := by
  choose i hi using fun p : Z => mem_iUnion.mp (S.covers p.property)
  exact metric_radius_of_equations hc (fun p => equation S (i p) p (hi p))

theorem metric_radius_exists (hs : Smooth Z) (hc : IsCompact Z) :
    ∃ r : X → ℝ, MetricRadius Z r :=
  metric_radius_of_equations hc fun p =>
    ((Ueda.Manuscript.surfaceCartanCore_from_anns X).cartier Z (hs.reduced hc.isClosed) p).some

end
end ANNS.ChapterV
