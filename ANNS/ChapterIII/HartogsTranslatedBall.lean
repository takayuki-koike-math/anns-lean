module

public import ANNS.ChapterIII.HartogsBall

/-! # ANNS III.2.147. Arbitrarily centered balls and compact holes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

open ComplexTangent FubiniStudy ComplexGeometry
variable {n : ℕ}

/-- The Euclidean ball in complex coordinates (the product type has the sup norm). -/
def euclideanBall (c : H n) (R : ℝ) := {z | FubiniStudy.sq (z-c) < R^2}

def ExtendsUniquely {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℂ) (U B : Set V) : Prop :=
  ∃ F, AnalyticOnNhd ℂ F B ∧ EqOn F f U ∧
    ∀ G, AnalyticOnNhd ℂ G B → EqOn G f U → EqOn G F B

theorem kugelsatz {K : Set (H n)} {c : H n} {f : H n → ℂ}
    (hn : 2 ≤ n) (hR : 0 < R) (hk : IsCompact K) (hs : K ⊆ euclideanBall c R)
    (hd : IsPreconnected (euclideanBall c R \ K))
    (hf : AnalyticOnNhd ℂ f (euclideanBall c R \ K)) :
    ExtendsUniquely f (euclideanBall c R \ K) (euclideanBall c R) := by
  cases n with
  | zero => omega
  | succ n =>
    let K' := (fun x => x-c) '' K
    have h' : IsCompact K' := hk.image (continuous_id.sub continuous_const)
    have hs' : K' ⊆ (Domains.ball (n+1) R : Set _) := by
      rintro _ ⟨x,hx,rfl⟩
      exact hs hx
    let W := (Domains.ball (n+1) R : Set _) \ K'
    have h₁ {x} (hx : x ∈ euclideanBall c R \ K) : x-c ∈ W := by
      refine ⟨hx.1,?_⟩
      rintro ⟨y,hy,he⟩
      exact hx.2 ((sub_left_inj.mp he) ▸ hy)
    have h₂ {y} (hy : y ∈ W) : y+c ∈ euclideanBall c R \ K := by
      refine ⟨show FubiniStudy.sq (y+c-c) < R^2 by rw [add_sub_cancel_right]; exact hy.1,
        fun h => hy.2 ⟨_,h,add_sub_cancel_right y c⟩⟩
    have hw : IsPreconnected W := by
      have he : W = (fun x => x-c) '' (euclideanBall c R \ K) := by
        ext y
        constructor
        · exact fun hy => ⟨_,h₂ hy,add_sub_cancel_right y c⟩
        rintro ⟨x,hx,rfl⟩
        exact h₁ hx
      rw [he]
      exact hd.image _ (continuous_id.sub continuous_const).continuousOn
    have ha : AnalyticOnNhd ℂ (fun y => f (y+c)) W :=
      fun y hy => (hf _ (h₂ hy)).comp_of_eq (show AnalyticAt ℂ (fun a => a+c) y from
        analyticAt_id.add analyticAt_const) rfl
    obtain ⟨F,hF,he,hu⟩ := kugelsatz_zero (by omega) hR h' hs' hw ha
    refine ⟨fun x => F (x-c),fun x hx => (hF (x-c) hx).comp_of_eq
      (show AnalyticAt ℂ (fun a => a-c) x from analyticAt_id.sub analyticAt_const) rfl,fun x hx => ?_,?_⟩
    · simpa using he (h₁ hx)
    intro G hG hg x hx
    have hga : AnalyticOnNhd ℂ (fun y => G (y+c)) (Domains.ball (n+1) R : Set _) := by
      intro y hy
      have hy' : y+c ∈ euclideanBall c R := by
        change FubiniStudy.sq (y+c-c) < R^2
        rw [add_sub_cancel_right]
        exact hy
      exact (hG _ hy').comp_of_eq (show AnalyticAt ℂ (fun a => a+c) y from
        analyticAt_id.add analyticAt_const) rfl
    simpa using hu _ hga (fun _ hy => hg (h₂ hy)) (show x-c ∈ (Domains.ball (n+1) R : Set _)
      from hx)

end ANNS.ChapterIII.Hartogs.Figure