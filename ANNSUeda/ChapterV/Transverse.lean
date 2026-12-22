module

public import ANNSUeda.ChapterV.Equation

/-! # ANNS V.4.6. Passing between local estimates in transverse coordinates and global growth. -/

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

theorem Radius.scale (h : Radius Z r) : Scale Z r := by
  intro V hv
  apply eventually_punctured_iff.mpr
  intro p hp
  obtain ⟨D,hd⟩ := h ⟨p,hp⟩
  have hp' := hd.positive (radial_pos D)
  obtain ⟨K,hK,hb⟩ := hd
  have hu : Tendsto (fun x => K * radial D x) (𝓝[Zᶜ] p) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul (tendsto_nhdsWithin_iff.mp (radial_tendsto D)).1
  have hr : Tendsto r (𝓝[Zᶜ] p) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (hp'.mono fun _ hx => hx.le) (hb.mono fun _ hx => hx.2.2.1),hp'⟩
  exact hr hv

theorem Radius.power_compare (h : Radius Z r) (D : Equation Z p) (ha : 0 ≤ a) :
    ComparableAt (𝓝[Zᶜ] p.val) (power r a) (power (radial D) a) :=
  (h.compare D).power (radial_pos D) ha

def Transverse (Z : Set X) (a : ℝ) (u : X → ℝ) : Prop :=
  ∀ (p : Z) (D : Equation Z p),
    ComparableAt (𝓝[Zᶜ] p.val) u (power (radial D) a)

def Below (Z : Set X) (a : ℝ) (u : X → ℝ) : Prop :=
  ∀ (p : Z) (D : Equation Z p) (ε : ℝ),0 < ε →
    ∀ᶠ x in 𝓝[Zᶜ] p.val, |u x| ≤ ε * ‖D.func x‖ ^ (-a)

theorem Radius.transverse_iff (h : Radius Z r) (hc : IsCompact Z) (ha : 0 ≤ a) :
    Transverse Z a u ↔ Comparable Z u (power r a) := by
  rw [comparable_iff hc]
  constructor
  · intro ht p hp
    obtain ⟨D,_⟩ := h ⟨p,hp⟩
    exact (ht _ D).trans (h.power_compare D ha).symm
  exact fun ht p D => (ht _ p.property).trans (h.power_compare D ha)

theorem Radius.below_iff (h : Radius Z r) (ha : 0 ≤ a) :
    Below Z a u ↔ Slower Z u (power r a) := by
  rw [slower_local]
  constructor
  · intro hu p hp ε he
    obtain ⟨D,_⟩ := h ⟨p,hp⟩
    obtain ⟨K,hK,hb⟩ := h.power_compare D ha
    filter_upwards [hu _ D (ε/K) (div_pos he hK),hb] with x hx hy
    have hh := hx.trans (mul_le_mul_of_nonneg_left hy.2.2.2 (div_pos he hK).le)
    rwa [← mul_assoc,div_mul_cancel₀ _ hK.ne'] at hh
  intro hu p D ε he
  obtain ⟨K,hK,hb⟩ := h.power_compare D ha
  filter_upwards [hu _ p.property (ε/K) (div_pos he hK),hb] with x hx hy
  have hh := hx.trans (mul_le_mul_of_nonneg_left hy.2.2.1 (div_pos he hK).le)
  rw [← mul_assoc,div_mul_cancel₀ _ hK.ne'] at hh
  exact hh

theorem Radius.below_iff_tendsto (h : Radius Z r) (ha : 0 ≤ a) :
    Below Z a u ↔ Tendsto (fun x => u x * r x ^ a) (punctured Z) (𝓝 0) :=
  (h.below_iff ha).trans (h.scale.slower_iff a)

theorem Radius.slower_iff (h : Radius Z r) (k : Radius Z s) (ha : 0 ≤ a) :
    Slower Z u (power r a) ↔ Slower Z u (power s a) :=
  (h.below_iff ha).symm.trans (k.below_iff ha)

end
end ANNS.ChapterV
