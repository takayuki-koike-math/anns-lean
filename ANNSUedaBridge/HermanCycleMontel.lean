module

public import ANNSUedaBridge.HermanCycleFamily

/-! # ANNS III.3.11. Normality on the open strip by the existing Montel theorem. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
variable {Uₙ : ℕ → CircleDeg1Liftˣ} {φ : ℕ → ℕ} {uₙ : ℕ → ℂ}

structure InteriorLimit (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ) (R : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ F (strip R)
  lu : TendstoLocallyUniformlyOn f F atTop (strip R)

theorem band_montel (b : ∀ n, BoundedLift (Uₙ n) (f n) θ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G, InteriorLimit (f ∘ φ) G R := by
  have a (n) : AnalyticOnNhd ℂ (f n) (strip R) :=
    fun z hz => (b n).hol z (show |z.im| < R from hz).le
  obtain ⟨G,φ,l,h,t⟩ := ANNS.ChapterIII.Uniformization.montel (strip_open R) a (by
    intro K sub co
    obtain ⟨M,u⟩ := co.isBounded.exists_norm_le
    refine ⟨1+(M+‖(θ:ℂ)‖),fun i z hz => ?_⟩
    have e := (b i).bound z (show |z.im| < R from sub hz).le
    linarith only [norm_le_norm_sub_add (f i z) (z+(θ:ℂ)),norm_add_le z (θ:ℂ),e,u z hz])
  exact ⟨φ,l,G,h,t⟩

theorem InteriorLimit.sub (b : InteriorLimit f F R) (v : Tendsto φ atTop atTop) :
    InteriorLimit (f ∘ φ) F R := by
  refine ⟨b.hol,?_⟩
  intro u h z hz
  obtain ⟨t,e,q⟩ := b.lu u h z hz
  exact ⟨t,e,v.eventually q⟩

theorem InteriorLimit.apply (b : InteriorLimit f F R) (a : ξ ∈ strip R)
    (t : Tendsto uₙ atTop (𝓝 ξ)) : Tendsto (fun n => f n (uₙ n)) atTop (𝓝 (F ξ)) := by
  apply b.lu.tendsto_comp (b.hol _ a).continuousAt.continuousWithinAt a
  rwa [(strip_open R).nhdsWithin_eq a]
end Herman
end
end ANNS.ChapterIII.Dynamics
