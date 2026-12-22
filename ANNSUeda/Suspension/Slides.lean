module

public import ANNSUeda.Suspension.Relation

/-! # ANNS IV.7. Holomorphic changes of sheet at every pair of equivalent points. -/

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

def slide (a : ℂ) (F : ℂ → ℂ) (t : ℂ × ℂ) : ℂ × ℂ := (t.1 + a, F t.2)

theorem slide_regular {a : ℂ} {F : ℂ → ℂ} (h : AnalyticAt ℂ F p.2) :
    AnalyticAt ℂ (slide a F) p := by
  have hl : AnalyticAt ℂ (@Prod.fst ℂ ℂ) p := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hr : AnalyticAt ℂ (@Prod.snd ℂ ℂ) p := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  exact (hl.add analyticAt_const).prod (h.comp hr)

def change (p q : ℂ × ℂ) : ℂ → ℂ :=
  if p.1.im = q.1.im then id else if q.1.im = p.1.im + S.τ.im then S.f.symm else S.f

def move (p q : ℂ × ℂ) : ℂ × ℂ → ℂ × ℂ := slide (q.1 - p.1) (S.change p q)

theorem movement (hp : p ∈ S.window) (hq : q ∈ S.window) (he : S.Related p q) :
    S.move p q p = q ∧ AnalyticAt ℂ (S.change p q) p.2 ∧
      ∀ᶠ t in 𝓝 p,S.Related t (S.move p q t) := by
  have be (t : ℂ × ℂ) : S.base t.1 = S.base (S.move p q t).1 := by
    change _ = S.base (t.1 + (q.1 - p.1))
    rw [map_add,map_sub,he.1,sub_self,add_zero]
  have hi (t : ℂ × ℂ) : (S.move p q t).1.im = t.1.im + (q.1.im - p.1.im) := by
    simp only [move,slide,Complex.add_im,Complex.sub_im]
  have hf : (S.move p q p).1 = q.1 := by simp [move,slide]
  rcases he.2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · have ec : S.change p q = id := ite_eq_left a
    refine ⟨Prod.ext hf ?_,by rw [ec]; exact analyticAt_id,Eventually.of_forall fun t =>
      ⟨be t,.inl ⟨by linarith [hi t],?_⟩⟩⟩ <;> simp [move,slide,ec,b]
  · have ec : S.change p q = S.f.symm := by
      rw [change,ite_eq_right (show p.1.im ≠ q.1.im by linarith [S.upper]),ite_eq_left a]
    have ht : p.2 ∈ S.f.target := b.symm ▸ S.f.map_source hq.2
    refine ⟨Prod.ext hf ?_,by rw [ec]; exact S.germ.inverse _ ht,?_⟩
    · simp only [move,slide,ec,b,S.f.left_inv hq.2]
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (S.f.open_target.mem_nhds ht)] with t h
    refine ⟨be t,.inr (.inl ⟨by linarith [hi t],?_⟩)⟩
    simp only [move,slide,ec,S.f.right_inv (show t.2 ∈ S.f.target from h)]
  · have ec : S.change p q = S.f := by
      rw [change,ite_eq_right (show p.1.im ≠ q.1.im by linarith [S.upper]),
        ite_eq_right (show q.1.im ≠ p.1.im + S.τ.im by linarith [S.upper])]
    refine ⟨Prod.ext hf ?_,by rw [ec]; exact S.germ.regular _ hp.2,Eventually.of_forall fun t =>
      ⟨be t,.inr (.inr ⟨by linarith [hi t],?_⟩)⟩⟩ <;> simp [move,slide,ec,b]

end Data

end
end ANNS.ChapterIV.Suspension
