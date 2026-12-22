module

public import ANNSUedaBridge.BothEnds

/-! # ANNS V.4.6. Ueda's existence and constancy theorems for smooth curves of positive finite type. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open Surface
variable [T2Space X]

variable {a b : ℝ} {u r : X → ℝ}
    (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (hf : FiniteType Z m)

include hs hc hk hf

/-- Ueda Theorem 1 with an extra smooth coefficient, normalized along Z.
The data of the defining equation are included at each point. -/
theorem theorem_4_6_factor (ha : (m:ℝ) < a) :
    ∃ (V : Set X) (φ : X → ℝ),IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧
      SmoothFactor Z a φ ∧ Transverse Z a φ := by
  obtain ⟨D⟩ := both_ends hs hc hk hf
  obtain ⟨V,ho,hz,h⟩ := D.strict a ha
  exact ⟨V,D.φ a,ho,hz,h,D.factor a,(D.factor a).transverse ((Nat.cast_nonneg m).trans ha.le)⟩

/-- ANNS V.4.6(i) with uniform two-sided growth on a single punctured neighborhood. -/
theorem theorem_4_6_i (hr : Radius Z r) (ha : (m:ℝ) < a) :
    ∃ (V : Set X) (φ : X → ℝ) (c C : ℝ),IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧
      0 < c ∧ 0 < C ∧ ∀ x ∈ V \ Z,
        c * r x ^ (-a) ≤ φ x ∧ φ x ≤ C * r x ^ (-a) := by
  obtain ⟨D⟩ := both_ends hs hc hk hf
  exact (D.strongEnd ha).with_bounds hc hr ((Nat.cast_nonneg m).trans ha.le)

/-- The normalized choice at exponent 2m, in the chosen equation at each center point. -/
theorem theorem_4_6_normalized :
    ∃ (V : Set X) (φ : X → ℝ),IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧ NormalizedAt Z m φ := by
  have hm : (0:ℝ) < m := by exact_mod_cast hf.1
  obtain ⟨V,φ,ho,hz,h,hn,_⟩ := theorem_4_6_factor hs hc hk hf
    (show (m:ℝ) < 2*m by linarith)
  exact ⟨V,φ,ho,hz,h,hn.normalized⟩

/-- Ueda Theorem 2 in local equations. One equation at each point suffices. -/
theorem theorem_4_6_local (hb : 0 < b) (hl : b < (m:ℝ))
    (hu : PshGerm Z u) (hg : LocalBelow Z b u) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M := by
  obtain ⟨D⟩ := both_ends hs hc hk hf
  have ha : (m:ℝ) < (m:ℝ)+1 := lt_add_one _
  exact (D.strongEnd ha).constant_local (D.negativeEnd hb hl) hs hc hk (by positivity) hb hu hg

/-- ANNS V.4.6(ii), using the limit formulation of little-o growth. -/
theorem theorem_4_6_ii (hr : Radius Z r) (hb : 0 < b) (hl : b < (m:ℝ))
    (hu : PshGerm Z u) (hg : Tendsto (fun x => u x * r x ^ b) (punctured Z) (𝓝 0)) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M := by
  obtain ⟨D⟩ := both_ends hs hc hk hf
  have ha : (m:ℝ) < (m:ℝ)+1 := lt_add_one _
  exact ((D.strongEnd ha).constant_limit (D.negativeEnd hb hl) hs hc hk hr
    (by positivity) hb hu hg).on_open

/-- Combined version in which the radius is an output. -/
theorem theorem_4_6 :
    ∃ r : X → ℝ, MetricRadius Z r ∧
      (∀ a : ℝ,(m:ℝ) < a → ∃ (V : Set X) (φ : X → ℝ) (c C : ℝ),
        IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧ 0 < c ∧ 0 < C ∧
        ∀ x ∈ V \ Z,c * r x ^ (-a) ≤ φ x ∧ φ x ≤ C * r x ^ (-a)) ∧
      ∀ (b : ℝ),0 < b → b < (m:ℝ) → ∀ u : X → ℝ, PshGerm Z u →
        Tendsto (fun x => u x * r x ^ b) (punctured Z) (𝓝 0) →
        ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M := by
  obtain ⟨r,hr⟩ := metric_radius_exists hs hc
  exact ⟨r,hr,fun _ => theorem_4_6_i hs hc hk hf hr.radius,
    fun _ hb hl _ => theorem_4_6_ii hs hc hk hf hr.radius hb hl⟩

end
end ANNS.ChapterV
