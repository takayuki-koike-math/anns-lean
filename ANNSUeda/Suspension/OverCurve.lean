module

public import ANNSUeda.Suspension.GeneratorBasis

/-! # ANNS IV.7. Germs of holomorphic maps over the marked elliptic curve preserving plaques. -/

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

variable (T : Data)

/-- Preservation of the foliation is tested on local plaques. There is
no requirement here that the transverse change commute with the given germ. -/
def RespectsPlaques (F : S.Surface → T.Surface) (x : S.Surface) : Prop :=
  ∃ a b, x ∈ (S.chart a).source ∧ F x ∈ (T.chart b).source ∧
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ v ∈ U, S.wcoord a y = S.wcoord a v →
      T.wcoord b (F y) = T.wcoord b (F v)

/-- All conditions are local along the compact centre. -/
structure Over (F : S.Surface → T.Surface) : Prop where
  fixes : ∀ t, F (S.zeroSection t) = T.zeroSection t
  hol : ∀ x ∈ S.center, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F x
  down : ∀ x ∈ S.center, T.down ∘ F =ᶠ[𝓝 x] S.down
  plaques : ∀ x ∈ S.center, S.RespectsPlaques T F x

def Isomorphic : Prop :=
  ∃ (F : S.Surface → T.Surface) (G : T.Surface → S.Surface),
    S.Over T F ∧ T.Over S G ∧ (∀ x ∈ S.center, G ∘ F =ᶠ[𝓝 x] id) ∧
      ∀ x ∈ T.center, F ∘ G =ᶠ[𝓝 x] id

/-- A biholomorphic conjugating germ, in the direction from S to T. -/
def Conjugate : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 ≠ 0 ∧
    T.f ∘ h =ᶠ[𝓝 (0:ℂ)] h ∘ S.f

def Along (F : S.Surface → T.Surface) (h : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ᶠ p : ℂ × ℂ in 𝓝 (z,0), F (S.point p) = T.point (p.1,h p.2)

theorem base_eq (e : S.τ = T.τ) : S.base = T.base := by
  apply AddMonoidHom.ext
  intro z
  change π (coeff S.τ z) = π (coeff T.τ z)
  rw [e]

theorem strip_eq (e : S.τ = T.τ) : S.strip = T.strip := by unfold strip; rw [e]

theorem zero_eq (e : S.τ = T.τ) (hz : z ∈ S.strip) :
    T.point (z,0) = T.zeroSection (S.base z) := by
  rw [S.base_eq T e]
  exact T.point_zero (S.strip_eq T e ▸ hz)

theorem center_rep {x : S.Surface} (hx : x ∈ S.center) :
    ∃ z ∈ S.strip,S.point (z,0) = x := by
  obtain ⟨a,ha⟩ := S.chart_cover x
  refine ⟨(S.chart a x).1,(S.chart_window ha).1,?_⟩
  rw [← (S.chart_center ha).mp hx]
  exact S.point_chart ha

end Data

end
end ANNS.ChapterIV.Suspension
