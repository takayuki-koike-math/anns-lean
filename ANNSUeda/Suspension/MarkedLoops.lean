module

public import ANNSUeda.Suspension.Horizontal

/-! # ANNS IV.7. The marked fundamental loops and their endpoint transport. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open scoped unitInterval

/-- The segment projects to a based loop for each period. -/
def segment (z : ℂ) (t : I) : ℂ := (t.val : ℂ) * z

theorem segment_continuous (z : ℂ) : Continuous (segment z) := by unfold segment; fun_prop

@[simp] theorem segment_start (z : ℂ) : segment z 0 = 0 := by simp [segment]
@[simp] theorem segment_end (z : ℂ) : segment z 1 = z := by simp [segment]

def marked (z : ℂ) (h : S.base z = 0) : Path (0 : Torus) 0 where
  toFun t := S.base (segment z t)
  continuous_toFun := S.lattice.local_homeomorph.continuous.comp (segment_continuous z)
  source' := by simp
  target' := by simpa using h

def first := S.marked 1 S.one
def second := S.marked S.τ S.tau

/-- Actual horizontal endpoint transport. Existence and uniqueness are required
on a neighbourhood of the origin in the initial fibre. -/
def Holonomy (γ : Path (0 : Torus) 0) (h : ℂ → ℂ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℂ), t ∈ S.f.source ∧ h t ∈ S.f.source ∧
    ∃ H : I → S.Surface, S.Horizontal H ∧ (∀ i, S.down (H i) = γ i) ∧
      H 0 = S.point (0,t) ∧ H 1 = S.point (0,h t) ∧
      ∀ G : I → S.Surface, S.Horizontal G → (∀ i, S.down (G i) = γ i) →
        G 0 = S.point (0,t) → G = H

theorem holonomy_marked (hz : S.base z = 0) (hs : ∀ t, segment z t ∈ S.strip)
    (h : ℂ → ℂ) (hw : ∀ᶠ t in 𝓝 (0:ℂ), h t ∈ S.f.source ∧ S.Related (z,t) (0,h t)) :
    S.Holonomy (S.marked z hz) h := by
  filter_upwards [S.f.open_source.mem_nhds S.germ.zero,hw] with t ht hh
  let H := fun i => S.point (segment z i,t)
  have hh' : S.Horizontal H := S.horizontal_point (segment_continuous z) hs ht
  have hd (i) : S.down (H i) = S.marked z hz i := S.down_point ⟨hs i,ht⟩
  have he : H 0 = S.point (0,t) := by simp [H]
  refine ⟨ht,hh.1,H,hh',hd,he,?_,fun G hg hd' h0 =>
    S.unique_horizontal hg hh' (fun i => (hd' i).trans (hd i).symm) (h0.trans he.symm)⟩
  simp only [H,segment_end]
  exact (S.point_eq (p := (z,t)) (q := (0,h t)) ⟨by simpa using hs 1,ht⟩ ⟨S.zero.1,hh.1⟩).mpr hh.2

theorem holonomy_first : S.Holonomy S.first id := by
  apply S.holonomy_marked S.one
  · intro i
    apply S.contains <;> simp [segment,S.upper.le]
  · filter_upwards [S.f.open_source.mem_nhds S.germ.zero] with t ht
    exact ⟨ht,S.one.trans (map_zero _).symm,.inl ⟨by simp,rfl⟩⟩

theorem holonomy_second : S.Holonomy S.second S.f := by
  apply S.holonomy_marked S.tau
  · intro i
    apply S.contains
    · simpa [segment] using mul_nonneg i.property.1 S.upper.le
    · simpa [segment] using mul_le_of_le_one_left S.upper.le i.property.2
  · have h : Tendsto S.f (𝓝 0) (𝓝 0) := by
      simpa only [S.germ.fixed] using (S.germ.e.continuousAt S.germ.zero).tendsto
    filter_upwards [h (S.f.open_source.mem_nhds S.germ.zero)] with t ht
    exact ⟨ht,S.tau.trans (map_zero _).symm,.inr (.inr ⟨by simp,rfl⟩)⟩

end Data

end
end ANNS.ChapterIV.Suspension
