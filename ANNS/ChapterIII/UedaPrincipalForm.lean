module

public import ANNS.ChapterIII.UedaSquaredModulus

/-! # ANNS V.4.6. Separating the oscillating unit factor from the second derivatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3440000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}

/-- a,b are the holomorphic derivatives of the pole and its conjugate
along u, and c,d those along v. The phase is unimodular. -/
def principalForm (t : ℝ) (θ a b c d : ℂ) : ℂ :=
  (t:ℂ) * (a * conj c + b * conj d) +
    ((t:ℂ)-1) * (θ * a * conj d + conj θ * b * conj c)

theorem phase_identity {z : ℂ} (hz : z ≠ 0) (a b c d : ℂ) :
    (a * conj z + z * b) * (conj d * conj z + z * conj c) / (z * conj z) =
      a * conj c + b * conj d + phase z * a * conj d + conj (phase z) * b * conj c := by
  have hn : conj z ≠ 0 := by simpa using hz
  simp only [phase,map_div₀,starRingEnd_self_apply]
  field_simp
  ring

theorem primary_modulus (h : ContDiffAt ℝ 2 f x) (hn : f x ≠ 0) (t : ℝ) (u v : E) :
    primary (modulus f) t x u v =
      principalForm t (phase (f x)) (D f x u) (D (co f) x u) (D f x v) (D (co f) x v) +
      (levi f x u v * conj (f x) + conj (levi f x v u * conj (f x))) := by
  have e : rc (modulus f) x = f x * conj (f x) := by rw [rc_modulus]; rfl
  rw [primary,levi_modulus h,d_modulus (dx h),db_modulus (dx h),e,
    phase_identity hn,principalForm,map_mul,starRingEnd_self_apply]
  ring

theorem entry_limit_rule {ι : Type} {l : Filter ι} {y u v : ι → E}
    {a b c d θ H : ℂ} (t ε : ℝ)
    (hf : ∀ᶠ i in l, ContDiffAt ℝ 2 f (y i))
    (hn : ∀ᶠ i in l, f (y i) ≠ 0)
    (hi : Tendsto (fun i => (f (y i))⁻¹) l (𝓝 0))
    (hθ : Tendsto (fun i => phase (f (y i))) l (𝓝 θ))
    (ha : Tendsto (fun i => D f (y i) (u i)) l (𝓝 a))
    (hb : Tendsto (fun i => D (co f) (y i) (u i)) l (𝓝 b))
    (hc : Tendsto (fun i => D f (y i) (v i)) l (𝓝 c))
    (hd : Tendsto (fun i => D (co f) (y i) (v i)) l (𝓝 d))
    (hl : Tendsto (fun i => levi f (y i) (u i) (v i) * conj (f (y i))) l (𝓝 0))
    (hr : Tendsto (fun i => levi f (y i) (v i) (u i) * conj (f (y i))) l (𝓝 0))
    {χ₀ α β : ℂ} (hχ : Tendsto (fun i => rc χ (y i)) l (𝓝 χ₀))
    (hc₁ : Tendsto (fun i => D (rc χ) (y i) (u i)) l (𝓝 α))
    (hc₂ : Tendsto (fun i => Db (rc χ) (y i) (v i)) l (𝓝 β))
    (hc₃ : Tendsto (fun i => levi (rc χ) (y i) (u i) (v i)) l (𝓝 H)) :
    Tendsto (fun i => entry (modulus f) χ t ε (y i) (u i) (v i)) l
      (𝓝 ((t:ℂ) * principalForm t θ a b c d + (ε:ℂ) * H)) := by
  have conj_lim {w : ι → ℂ} {z : ℂ} (hw : Tendsto w l (𝓝 z)) :
      Tendsto (fun i => conj (w i)) l (𝓝 (conj z)) :=
    (Complex.continuous_conj.tendsto _).comp hw
  have hm : Tendsto (fun i => (rc (modulus f) (y i))⁻¹) l (𝓝 0) := by
    simp only [rc_modulus,co,mul_inv,← map_inv₀]
    simpa only [map_zero,zero_mul] using hi.mul (conj_lim hi)
  have hp (r : ℝ) : Tendsto (fun i => primary (modulus f) r (y i) (u i) (v i)) l
      (𝓝 (principalForm r θ a b c d)) := by
    have h₁ := ((tendsto_const_nhds (x := (r:ℂ))).mul
      ((ha.mul (conj_lim hc)).add (hb.mul (conj_lim hd)))).add
      ((tendsto_const_nhds (x := (r:ℂ)-1)).mul
        (((hθ.mul ha).mul (conj_lim hd)).add (((conj_lim hθ).mul hb).mul (conj_lim hc))))
    have h₂ := h₁.add (hl.add (conj_lim hr))
    simp only [map_zero,add_zero] at h₂
    apply h₂.congr'
    filter_upwards [hf,hn] with i h n
    exact (primary_modulus h n r (u i) (v i)).symm
  have h₁ : Tendsto (fun i => relativeD (modulus f) (y i) (u i)) l (𝓝 0) := by
    have e := (ha.mul hi).add (hb.mul (conj_lim hi))
    simp only [map_zero,mul_zero,add_zero] at e
    exact e.congr' ((hf.and hn).mono fun i h => (relative_modulus (dx h.1) h.2 (u i)).symm)
  have h₂ : Tendsto (fun i => relativeD (modulus f) (y i) (v i)) l (𝓝 0) := by
    have e := (hc.mul hi).add (hd.mul (conj_lim hi))
    simp only [map_zero,mul_zero,add_zero] at e
    exact e.congr' ((hf.and hn).mono fun i h => (relative_modulus (dx h.1) h.2 (v i)).symm)
  have e := ((hc₂.mul h₁).add (hc₁.mul (conj_lim h₂))).add ((hχ.mul (hp (t-1))).mul hm)
  have g := ((tendsto_const_nhds (x := (t:ℂ))).mul (hp t)).add
    ((tendsto_const_nhds (x := (ε:ℂ))).mul (hc₃.add
      ((tendsto_const_nhds (x := (t:ℂ)-1)).mul e)))
  simp only [map_zero,mul_zero,add_zero] at g
  exact g

end ANNS.ChapterIII.UedaLevi
