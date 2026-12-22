module

public import ANNSUedaBridge.RadiusProjection

/-! # ANNS III.3.11. The intermediate value property by a right endpoint argument. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


/-- Open disk of radius r, and no normalized solution on any larger one. -/
def Exact (α r : ℝ) : Prop := Available α r ∧ ∀ s, r < s → ¬Available α s

theorem Available.irrational (u : Available α r) : Irrational α :=
  u.choose_spec.irrational

theorem Available.exact_right (a : Available α r) (ht : 0 < t) (lt : t < r)
    (l : α < β) : ∃ γ, α < γ ∧ γ < β ∧ Exact γ t := by
  obtain ⟨q,hq,vq⟩ := exists_rat_btwn l
  let S := Icc α (q:ℝ) ∩ {x | Available x t}
  have c : IsCompact S := isCompact_Icc.inter_right (available_closed ht)
  obtain ⟨u,hu,w⟩ := a.larger ht lt hq
  have e : u ∈ S := ⟨⟨hu.le,w.1.le⟩,w.2⟩
  obtain ⟨γ,m,p⟩ := c.exists_isMaxOn ⟨u,e⟩ continuousOn_id
  have b : Available γ t := m.2
  have d := hu.trans_le (show u ≤ γ from p e)
  have y : γ < q := lt_of_le_of_ne m.1.2 (b.irrational.ne_rat q)
  refine ⟨γ,d,y.trans vq,b,?_⟩
  intro s hs h
  obtain ⟨z,hz,zq,tz⟩ := h.larger ht hs y
  exact hz.not_ge (p (show z ∈ S from ⟨⟨(d.trans hz).le,zq.le⟩,tz⟩))

end Stability
end
end ANNS.ChapterIII.Dynamics
