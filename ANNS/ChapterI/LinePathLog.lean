module

public import ANNS.ChapterI.LinePathFrame
public import ANNS.ChapterI.LineAverage

/-! # Continuation of frames by normalized logarithms of their ratios
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open unitInterval CousinData
variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cocycle ι X ℂˣ} {F : Y → X} {V W : Set Y} {u v : ι → Y → ℂˣ}
variable {H : I × Y → X}

/-- Logarithms vanish at time zero, even on disconnected overlaps. -/
theorem lift_ratio {q : I × Y → ℂˣ} (hc : ContinuousOn q (univ ×ˢ V))
    (h₀ : ∀ y ∈ V,q (0,y) = 1) :
    ∃ L : I × Y → ℂ,ContinuousOn L (univ ×ˢ V) ∧
    (∀ t y,y ∈ V → Exp (L (t,y)) = q (t,y)) ∧ ∀ y ∈ V,L (0,y) = 0 := by
  let f := fun z : I × V ↦ (z.1,z.2.val)
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨l,hl,he,hz⟩ := log_lift (q ∘ f)
    (hc.comp_continuous hf (fun z ↦ ⟨trivial,z.2.property⟩)) 0
    (fun y ↦ (h₀ _ y.property).trans exp_zero.symm)
  let L := fun z : I × Y ↦ if h : z.2 ∈ V then l (z.1,⟨z.2,h⟩) else 0
  have h (t) (y) (hy : y ∈ V) : L (t,y) = l (t,⟨y,hy⟩) := dite_eq_left hy
  refine ⟨L,?_,fun t y hy ↦ (congrArg Exp (h t y hy)).trans (he _),
    fun y hy ↦ (h 0 y hy).trans (hz _)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let r := fun z : ↥((univ : Set I) ×ˢ V) ↦ (z.val.1,(⟨z.val.2,z.property.2⟩ : V))
  have hr : Continuous r := by unfold r;fun_prop
  exact (show ((univ : Set I) ×ˢ V).domRestrict L = l ∘ r from
    funext fun z ↦ h _ _ z.property.2).symm ▸ (hl.comp hr)

theorem log_identity {f g h : I → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ t,Exp (f t) / Exp (g t) = Exp (h t))
    (h₀ : f 0 = 0) (h₁ : g 0 = 0) (h₂ : h 0 = 0) :
    f 1 - g 1 = h 1 := by
  have e := integral_constant ((hf.sub hg).sub hh)
    (fun t ↦ by simp only [Pi.sub_apply,exp_sub,he,div_self']) 1 0
  simpa only [Pi.sub_apply,h₀,h₁,h₂,sub_self,sub_eq_zero] using e

theorem path_logs (hH : Continuous H) {O : κ → Set Y} {s : κ → ι → I × Y → ℂˣ}
    (hs : ∀ i,Frame c H (univ ×ˢ O i) (s i))
    (hz : ∀ i j k y,s i k (0,y) = s j k (0,y)) :
    ∃ a : κ → κ → Y → ℂ,(∀ i j,ContinuousOn (a i j) (O i ∩ O j)) ∧
      (∀ i j k y,y ∈ O i → y ∈ O j → y ∈ O k → a i k y - a j k y = a i j y) ∧
      ∀ i j y,y ∈ O i → y ∈ O j → Exp (a i j y) = ratio c H (s i) (s j) (1,y) := by
  have h (i j : κ) := (ratio_cont hH (hs i) (hs j)).mono
    (show (univ : Set I) ×ˢ (O i ∩ O j) ⊆ (univ ×ˢ O i) ∩ (univ ×ˢ O j)
      from fun _ h ↦ ⟨⟨trivial,h.2.1⟩,trivial,h.2.2⟩)
  have h₀ (i j : κ) (y : Y) (_ : y ∈ O i ∩ O j) :
      ratio c H (s i) (s j) (0,y) = 1 := by unfold ratio;rw [hz i j,div_self']
  choose L hL he hl using fun i j ↦ lift_ratio (h i j) (h₀ i j)
  refine ⟨fun i j y ↦ L i j (1,y),fun i j ↦
    (hL i j).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h ↦ ⟨trivial,h⟩),
    ?_,fun i j y hi hj ↦ he i j 1 y ⟨hi,hj⟩⟩
  intro i j k y hi hj hk
  have ct (a b) (ha : y ∈ O a) (hb : y ∈ O b) : Continuous (fun t ↦ L a b (t,y)) :=
    (hL a b).comp_continuous (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial,ha,hb⟩)
  apply log_identity (ct i k hi hk) (ct j k hj hk) (ct i j hi hj) _
    (hl _ _ _ ⟨hi,hk⟩) (hl _ _ _ ⟨hj,hk⟩) (hl _ _ _ ⟨hi,hj⟩)
  intro t
  rw [he _ _ _ _ ⟨hi,hk⟩,he _ _ _ _ ⟨hj,hk⟩,he _ _ _ _ ⟨hi,hj⟩]
  exact div_div_div_cancel_right _ _ _

end ANNS.LineClass
