module

public import ANNS.ChapterIII.KazamaKernel
public import ANNS.ChapterI.LaurentUniqueness

/-! # ANNS III.2.198. A normalized Laurent splitting on the punctured plane and its constant coefficient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence

abbrev raw (f : Space starPlane) : ℂ → ℂ := extend (values starPlane f)

theorem punctured (f : Space starPlane) : OnPunctured (raw f) := analytic f

theorem raw_add (f g : Space starPlane) (hz : z ≠ 0) : raw (f+g) z = raw f z + raw g z := by
  have h : z ∈ starPlane := hz
  simp only [raw,extend_eq _ h,map_add]
  rfl

theorem raw_smul (c : ℂ) (f : Space starPlane) (hz : z ≠ 0) : raw (c • f) z = c * raw f z := by
  have h : z ∈ starPlane := hz
  simp only [raw,extend_eq _ h,map_smul]
  rfl

theorem raw_const (c : ℂ) (hz : z ≠ 0) : raw (constants c) z = c := by
  rw [raw,extend_eq _ (show z ∈ starPlane from hz),constant_value]

theorem raw_shift (p : stable u starPlane) (f : Space starPlane) (hz : z ≠ 0) :
    raw (operator p f) z = raw f (u*z) - raw f z :=
  D_eval p (show Hol starPlane from f) hz

def term (f : Space starPlane) : ℂ := positive (raw f) 0

def Entire (f : ℂ → ℂ) : Prop := ∀ z : ℂ, AnalyticAt ℂ f z

theorem normalized (f : Space starPlane) {g h : ℂ → ℂ}
    (a : Entire g) (b : Entire h) (h0 : h 0 = 0)
    (d : ∀ z : ℂ, z ≠ 0 → raw f z = g z + h z⁻¹) : term f = g 0 := by
  have m {g h : ℂ → ℂ} (ha : Entire g) (hb : Entire h) (hh : h 0 = 0)
      (hd : ∀ z : ℂ, z ≠ 0 → raw f z = g z + h z⁻¹) :
      AnnularCauchy.inner 1 2 (raw f) 0 = g 0 := by
    have w {x : ℂ} (hx : x ∈ AnnularCauchy.annulus 1 2) : x ≠ 0 :=
      norm_pos_iff.mp (zero_lt_one.trans hx.1)
    exact (SphereDifference.unique_normalization (f:=raw f) (g:=g) (h:=h)
      zero_lt_one (by norm_num : (1:ℝ) < 2)
      (fun x hx => ((punctured f x (w hx)).differentiableAt).differentiableWithinAt)
      (fun x _ => (ha x).differentiableAt.differentiableWithinAt)
      (fun x _ => (hb x).differentiableAt.differentiableWithinAt) hh
      (fun x hx => (hd x (w hx)).symm)).1 (mem_ball_self (by norm_num))
  exact (m (punctured f).positive_analytic (punctured f).negative_analytic
    (by simp [negative]) (fun _ => decompose _)).symm.trans (m a b h0 d)

theorem parts (f : Space starPlane) : ∃ g h : ℂ → ℂ, Entire g ∧ Entire h ∧
    g 0 = term f ∧ h 0 = 0 ∧ ∀ z : ℂ,z ≠ 0 → raw f z = g z + h z⁻¹ := by
  obtain ⟨g,h,a,b,c,d⟩ := Oka.Grauert.Laurent.split (punctured f)
  exact ⟨g,h,a,b,(normalized f a b c d).symm,c,d⟩

def meanLin : Space starPlane →ₗ[ℂ] ℂ where
  toFun := term
  map_add' f j := by
    obtain ⟨g,h,a,b,r,t,d⟩ := parts f
    obtain ⟨s,l,c,k,v,x,e⟩ := parts j
    rw [← r,← v]
    exact normalized (f+j) (g:=fun y => g y + s y) (h:=fun y => h y + l y)
      (fun y => (a y).add (c y)) (fun y => (b y).add (k y)) (by simp [t,x])
      (fun y hy => by rw [raw_add f j hy,d y hy,e y hy];ring)
  map_smul' c f := by
    obtain ⟨g,h,a,b,r,t,d⟩ := parts f
    rw [← r]
    exact normalized (c • f) (g:=fun y => c * g y) (h:=fun y => c * h y)
      (fun y => analyticAt_const.mul (a y)) (fun y => analyticAt_const.mul (b y)) (by simp [t])
      (fun y hy => by rw [raw_smul c f hy,d y hy,mul_add])

end ANNS.ChapterIII.Kazama
