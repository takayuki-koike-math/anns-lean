module

public import ANNSUedaBridge.LittleO
public import ANNSUeda.ChapterV.DiscCriterion

/-! # ANNS V.4.6. Simultaneous disc subharmonicity, strict positivity and the normalized local formula. -/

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

open Asymptotics

variable {a b : ℝ} {u r : X → ℝ}
    (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (hf : FiniteType Z m)

include hs hc hk hf

/-- The same potential passes every holomorphic disc test, has strictly positive Levi
form, and realizes the prescribed local singularity with a positive smooth factor. -/
theorem theorem_4_6_disc (ha : (m:ℝ) < a) :
    ∃ (V : Set X) (φ : X → ℝ),IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧
      Psh (V \ Z) φ ∧ SmoothFactor Z a φ ∧ Transverse Z a φ := by
  obtain ⟨V,φ,ho,hz,h,hn,ht⟩ := theorem_4_6_factor hs hc hk hf ha
  exact ⟨V,φ,ho,hz,h,h.psh (ho.sdiff hc.isClosed),hn,ht⟩

theorem theorem_4_6_disc_normalized :
    ∃ (V : Set X) (φ : X → ℝ),IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧
      Psh (V \ Z) φ ∧ NormalizedAt Z m φ ∧ Transverse Z (2*m) φ := by
  have hm : (0:ℝ) < m := by exact_mod_cast hf.1
  obtain ⟨V,φ,ho,hz,h,hp,hn,ht⟩ :=
    theorem_4_6_disc hs hc hk hf (show (m:ℝ) < 2*m by linarith)
  exact ⟨V,φ,ho,hz,h,hp,hn.normalized,ht⟩

/-- Big O at any strictly lower power, including bounded functions. -/
theorem theorem_4_6_bigO (hr : Radius Z r) (hl : b < (m:ℝ))
    (hu : PshGerm Z u) (hg : u =O[punctured Z] power r b) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M := by
  have hm : (0:ℝ) < m := by exact_mod_cast hf.1
  obtain ⟨d,hd,hm'⟩ := exists_between (max_lt hl hm)
  have hpos : ∀ᶠ x in punctured Z,0 ≤ power r d x := by
    filter_upwards [hr.scale.pos] with x hx using Real.rpow_nonneg hx.le _
  have h := (slower_iff_isLittleO hpos).mp (hr.scale.slower ((le_max_left _ _).trans_lt hd))
  exact theorem_4_6_little_o hs hc hk hf hr ((le_max_right _ _).trans_lt hd) hm'
    hu (hg.trans_isLittleO h)

/-- A smooth function only needs a test of its chart Levi form. -/
theorem theorem_4_6_smooth {U : Set X} (ho : IsOpen U) (hz : Z ⊆ U)
    (hu : SmoothOn u (U \ Z)) (hlv : ∀ x ∈ U \ Z,∀ v : E,0 ≤ levi u x v)
    (hb : 0 < b) (hl : b < (m:ℝ)) (hg : LocalBelow Z b u) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V \ Z,u x = M := by
  have hp := (psh_iff_levi (ho.sdiff hc.isClosed) hu).mpr hlv
  obtain ⟨W,M,hw,hz',he⟩ := theorem_4_6_local hs hc hk hf hb hl ⟨U,ho,hz,hp⟩ hg
  exact ⟨W ∩ U,M,hw.inter ho,subset_inter hz' hz,inter_subset_right,
    fun y hy => he _ ⟨hy.1.1,hy.2⟩⟩

end
end ANNS.ChapterV
