module

public import ANNSUeda.ChapterV.ChartSigns

/-! # ANNS V.4.6. Tests in one defining coordinate per point and a common punctured neighborhood. -/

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

/-- Local little-o in one (arbitrarily chosen) transverse equation at each point. -/
def LocalBelow (Z : Set X) (b : ℝ) (u : X → ℝ) : Prop :=
  ∀ p : Z,∃ D : Equation Z p,∀ ε : ℝ,0 < ε →
    ∀ᶠ x in 𝓝[Zᶜ] p.val, |u x| ≤ ε * ‖D.func x‖ ^ (-b)

theorem LocalBelow.below (h : LocalBelow Z b u) (hb : 0 ≤ b) : Below Z b u := by
  intro p D ε he
  obtain ⟨E,hE⟩ := h p
  obtain ⟨K,hK,hcmp⟩ := ((radial_compare E D).mono nhdsWithin_le_nhds).power (radial_pos D) hb
  filter_upwards [hE (ε/K) (div_pos he hK),hcmp] with x hx hy
  have hh := hx.trans (mul_le_mul_of_nonneg_left hy.2.2.1 (div_pos he hK).le)
  rw [← mul_assoc,div_mul_cancel₀ _ hK.ne'] at hh
  exact hh

theorem Radius.local_iff (h : Radius Z r) (hb : 0 ≤ b) :
    LocalBelow Z b u ↔ Slower Z u (power r b) := by
  refine ⟨fun hl => (h.below_iff hb).mp (hl.below hb),?_⟩
  intro hl p
  obtain ⟨D,_⟩ := h p
  exact ⟨D,(h.below_iff hb).mpr hl p D⟩

theorem StrongEnd.with_radius (h : StrongEnd Z a) (hc : IsCompact Z)
    (hr : Radius Z r) (ha : 0 ≤ a) :
    ∃ (U : Set X) (φ : X → ℝ),IsOpen U ∧ Z ⊆ U ∧ Strong (U \ Z) φ ∧
      Comparable Z φ (power r a) := by
  obtain ⟨U,φ,ho,hs,hp,ht⟩ := h
  exact ⟨U,φ,ho,hs,hp,(hr.transverse_iff hc ha).mp ht⟩

theorem StrongEnd.with_bounds (h : StrongEnd Z a) (hc : IsCompact Z)
    (hr : Radius Z r) (ha : 0 ≤ a) :
    ∃ (U : Set X) (φ : X → ℝ) (c C : ℝ),IsOpen U ∧ Z ⊆ U ∧ Strong (U \ Z) φ ∧
      0 < c ∧ 0 < C ∧ ∀ x ∈ U \ Z,
        c * (r x) ^ (-a) ≤ φ x ∧ φ x ≤ C * (r x) ^ (-a) := by
  obtain ⟨U,φ,ho,hs,hp,ht⟩ := h.with_radius hc hr ha
  obtain ⟨c,C,hc',hC,he⟩ := ht.bounds
  obtain ⟨W,hw,hz,hsub,hh⟩ := shrink he (ho.mem_nhdsSet.mpr hs)
  exact ⟨W,φ,c,C,hw,hz,⟨hp.1.mono (fun _ h => ⟨hsub h.1,h.2⟩),
    fun x hx => hp.2 x ⟨hsub hx.1,hx.2⟩⟩,hc',hC,fun x hx => (hh x hx).2⟩

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem Constant.on_open (h : Constant Z u) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M := by
  obtain ⟨M,he⟩ := h
  obtain ⟨V,hV,hz,hc⟩ := eventually_punctured.mp he
  exact ⟨V,M,hV,hz,hc⟩

end
end ANNS.ChapterV
