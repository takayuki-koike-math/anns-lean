module

public import ANNS.ChapterIII.KazamaCechOne

/-! # ANNS III.2.199. Matching of the two normalized parts for a zero-cocycle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
variable (A : Windows a) (p : stable u U)

def matched (A : Windows a) (p : stable u U) (f : E0 A U) : Prop :=
  differential A p f = 0

theorem equations (f : E0 A U) (e : matched A p f) :
    (∀ z ∈ annulus A.m A.M,∀ w ∈ U,rep f.1 (z,w) = rep f.2 (z,w)) ∧
    ∀ z ∈ annulus A.l A.h,∀ w ∈ U,rep f.1 (z,w) = rep f.2 (a*z,u*w) := by
  unfold matched at e
  constructor
  · intro z hz w hw
    have k := middle_apply A p f ⟨(z,w),hz,hw⟩
    rw [e] at k
    exact (sub_eq_zero.mp k.symm).symm
  intro z hz w hw
  have k := seam_apply A p f ⟨(z,w),hz,hw⟩
  rw [e] at k
  exact (sub_eq_zero.mp k.symm).symm

theorem comparison {v : ℂ} {b B : ℝ} (hf : Regular U r R F) (hg : Regular U b B G)
    (i : 0 < r) (j : r < R) (l : 0 < b) (m : b < B)
    (q : 0 < s) (d : s < t) (L : b ≤ s) (H : t ≤ B)
    (k : Fits a s t r R) (hv : v ∈ U) (hw : w ∈ U)
    (e : ∀ z ∈ annulus s t,G (z,w) = F (a*z,v)) :
    (∀ z, ‖z‖ < t → plus b B G (z,w) = plus r R F (a*z,v)) ∧
    (∀ z, ‖z‖ < s⁻¹ → minus b B G (z,w) = minus r R F (a⁻¹*z,v)) := by
  have hg' : Regular U s t G := hg.mono fun _ hx =>
    ⟨⟨L.trans_lt hx.1.1,hx.1.2.trans_le H⟩,hx.2⟩
  have d₁ := transport hf hg' i j q d k hv hw e
  have d₂ := transport hg hg' l m q d (fits_one L H) hw hw
    (by intro z _;rw [one_mul])
  simp only [inv_one,one_mul] at d₂
  exact ⟨fun z hz => (d₂.1 z hz).symm.trans (d₁.1 z hz),
    fun z hz => (d₂.2 z hz).symm.trans (d₁.2 z hz)⟩

theorem match_mid (f : E0 A U) (e : matched A p f) (hw : w ∈ U) :
    (∀ z, ‖z‖ < A.M → plus A.l A.M (rep f.1) (z,w) = plus A.m A.top (rep f.2) (z,w)) ∧
    ∀ z, ‖z‖ < A.m⁻¹ → minus A.l A.M (rep f.1) (z,w) = minus A.m A.top (rep f.2) (z,w) := by
  have d := comparison (regular_rep f.2) (regular_rep f.1) A.mpos A.second A.pos A.first
    A.mpos A.middle A.lm.le le_rfl (fits_one le_rfl A.max_lt_top.le) hw hw (by
      intro z hz
      rw [one_mul]
      exact (equations A p f e).1 z hz w hw)
  simpa only [inv_one,one_mul] using d

theorem match_seam (f : E0 A U) (e : matched A p f) (hw : w ∈ U) :
    (∀ z, ‖z‖ < A.h → plus A.l A.M (rep f.1) (z,w) = plus A.m A.top (rep f.2) (a*z,u*w)) ∧
    ∀ z, ‖z‖ < A.l⁻¹ → minus A.l A.M (rep f.1) (z,w) = minus A.m A.top (rep f.2) (a⁻¹*z,u*w) :=
  comparison (regular_rep f.2) (regular_rep f.1) A.mpos A.second A.pos A.first
    A.pos A.seam le_rfl A.below.le (seamFit A) (p _ hw) hw
    (fun z hz => (equations A p f e).2 z hz w hw)

theorem match_mean (f : E0 A U) (e : matched A p f) :
    bandMean A.pos A.first f.1 = bandMean A.mpos A.second f.2 := by
  apply values_ext
  intro w
  exact (match_mid A p f e w.property).1 0 (by rw [norm_zero];exact A.Mpos)

theorem match_fixed (f : E0 A U) (e : matched A p f) :
    operator p (bandMean A.mpos A.second f.2) = 0 := by
  rw [← average_differential A p f,show differential A p f = 0 from e,map_zero]

end ANNS.ChapterIII.Kazama.Suspension
