module

public import ANNSUeda.ChapterV.Power

/-! # ANNS V.4.6. Actual transverse defining functions, changes of equation and radial scales. -/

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

abbrev Equation (Z : Set X) (p : Z) := Conormal.DefiningEquationAt (E := ℂ × ℂ) Z p

def equation (S : Cover Z J Ω) (j : J) (p : Z) (h : p.val ∈ S.domain j) : Equation Z p where
  domain := S.domain j
  isOpen := S.isOpen j
  point_mem := h
  func := S.coord j
  holomorphic := S.holomorphic j
  zero_iff := S.zero_iff j
  generates := S.generates j

def radial (D : Equation Z p) (x : X) : ℝ := ‖D.func x‖

theorem radial_pos (D : Equation Z p) : ∀ᶠ x in 𝓝[Zᶜ] p.val,0 < radial D x := by
  refine eventually_inf_principal.mpr ?_
  filter_upwards [D.isOpen.mem_nhds D.point_mem] with x hx hn
  exact norm_pos_iff.mpr (fun hz => hn ((D.zero_iff x hx).mp hz))

theorem radial_tendsto (D : Equation Z p) :
    Tendsto (radial D) (𝓝[Zᶜ] p.val) (𝓝[>] 0) := by
  have h := (D.holomorphic.continuousOn.continuousAt (D.isOpen.mem_nhds D.point_mem)).norm
  have hz : radial D p.val = 0 := by
    rw [radial,D.vanishes _ ⟨p.property,D.point_mem⟩,norm_zero]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,radial_pos D⟩
  rw [← hz]
  exact h.continuousWithinAt

theorem equation_unit (D E : Equation Z p) :
    ∃ f : X → ℂ, ∀ᶠ x in 𝓝 p.val,ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f x ∧ f x ≠ 0 ∧
      D.func x = f x * E.func x := by
  let U := D.domain ∩ E.domain
  have ho := D.isOpen.inter E.isOpen
  have hp : p.val ∈ U := ⟨D.point_mem,E.point_mem⟩
  obtain ⟨W,f,hw,hp',_,hf,hn,he⟩ :=
    Main.exists_local_unit_factor_of_pointIdeal_eq D.func E.func U ho
      (D.holomorphic.mono inter_subset_left) (E.holomorphic.mono inter_subset_right)
      p.val hp (by
        rw [Main.scalarPointGerm_restrict D.domain U D.isOpen ho inter_subset_left
            D.func D.holomorphic p.val hp,
          Main.scalarPointGerm_restrict E.domain U E.isOpen ho inter_subset_right
            E.func E.holomorphic p.val hp]
        exact (D.generates _ ⟨p.property,hp.1⟩).trans (E.generates _ ⟨p.property,hp.2⟩).symm)
  refine ⟨f,?_⟩
  filter_upwards [hw.mem_nhds hp'] with x hx
  exact ⟨hf.contMDiffAt (hw.mem_nhds hx),hn x hx,he x hx⟩

theorem radial_compare (D E : Equation Z p) :
    ComparableAt (𝓝 p.val) (radial D) (radial E) := by
  obtain ⟨f,h⟩ := equation_unit D E
  obtain ⟨hf,hn,_⟩ := h.self_of_nhds
  have ht := hf.continuousAt.norm
  have hp := norm_pos_iff.mpr hn
  refine ComparableAt.of_bounds (half_pos hp) (add_pos hp zero_lt_one) ?_
  filter_upwards [h,ht.eventually (lt_mem_nhds (half_lt_self hp)),
    ht.eventually (gt_mem_nhds (lt_add_one _))] with x hx hlo hhi
  unfold radial
  rw [hx.2.2,norm_mul]
  exact ⟨norm_nonneg _,mul_le_mul_of_nonneg_right (le_of_lt hlo) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (le_of_lt hhi) (norm_nonneg _)⟩

/-- Local comparison with the norm of a single defining equation through
each point. It follows for every equation through that point. -/
def Radius (Z : Set X) (r : X → ℝ) : Prop :=
  ∀ p : Z,∃ D : Equation Z p,ComparableAt (𝓝[Zᶜ] p.val) r (radial D)

theorem Radius.compare (h : Radius Z r) (D : Equation Z p) :
    ComparableAt (𝓝[Zᶜ] p.val) r (radial D) := by
  obtain ⟨E,he⟩ := h p
  exact he.trans ((radial_compare E D).mono nhdsWithin_le_nhds)

theorem Radius.unique (h : Radius Z r) (k : Radius Z s) (hc : IsCompact Z) :
    Comparable Z r s := by
  apply (comparable_iff hc).mpr
  intro p hp
  obtain ⟨D,hd⟩ := h ⟨p,hp⟩
  exact hd.trans (k.compare D).symm

end
end ANNS.ChapterV
