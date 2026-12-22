module

public import ANNS.ChapterIII.ToroidalGenerators

/-! # ANNS III.2.202. Integrating a closed pair of entire differences along integer paths -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {P Q : E}

def Compatible (P Q : E) (f g : E → ℂ) : Prop :=
  ∀ x, f (x + Q) - f x = g (x + P) - g x

theorem Compatible.symm (e : Compatible P Q f g) : Compatible Q P g f :=
  fun x => (e x).symm

def segment (P : E) (f : E → ℂ) (m : ℤ) (x : E) : ℂ :=
  along (fun i => f (x + i • P)) m

theorem segment_hol (h : Holomorphic f) (m : ℤ) : Holomorphic (segment P f m) :=
  fun x => along_analytic (fun i z => f (z + i • P)) (fun i => h.translated (i • P) x) m

@[simp] theorem segment_zero : segment P f 0 x = 0 := along_zero _

@[simp] theorem segment_one : segment P f 1 x = f x := by
  unfold segment
  rw [show (1:ℤ) = 0+1 from rfl,along_next,along_zero,zero_add,zero_smul,add_zero]

theorem segment_add (m n : ℤ) :
    segment P f (m+n) x = segment P f m (x+n • P) + segment P f n x := by
  unfold segment
  rw [along_shift]
  simp only [add_smul]
  congr 2
  funext j
  rw [add_comm (j • P),add_assoc]

theorem Compatible.segment_left (e : Compatible P Q f g) (m : ℤ) :
    Compatible (m • P) Q (segment P f m) g := by
  intro x
  induction m using by_step with
  | p => rw [segment_zero,segment_zero,zero_smul,add_zero,sub_self,sub_self]
  | e n =>
    rw [add_comm n,segment_add,segment_add,segment_one,segment_one,add_smul,one_smul,
      add_right_comm x Q,add_comm P,← add_assoc]
    have h := e (x+n • P)
    constructor
    · intro i; linear_combination i - h
    · intro i; linear_combination i + h

theorem Compatible.rectangle (e : Compatible P Q f g) (m n : ℤ) :
    Compatible (m • P) (n • Q) (segment P f m) (segment Q g n) :=
  ((e.segment_left m).symm.segment_left n).symm

theorem per_coordinates (k : Index) : per k = k.1 • p₁ + k.2 • p₂ := by
  unfold p₁ p₂
  rw [← map_zsmul,← map_zsmul,← map_add]
  simp [Prod.smul_mk,Prod.mk_add_mk]

def integratePair (hf : Holomorphic f) (hg : Holomorphic g) (e : Compatible p₁ p₂ f g) :
    Summand per where
  value k x := segment p₁ f k.1 (x + k.2 • p₂) + segment p₂ g k.2 x
  hol k := ((segment_hol hf k.1).translated _).add (segment_hol hg k.2)
  add k l x := by
    have h := e.rectangle l.1 k.2 (x + l.2 • p₂)
    rw [Prod.fst_add,Prod.snd_add,segment_add,segment_add,per_coordinates l,add_smul,
      show x + (k.2 • p₂+l.2 • p₂) = x+l.2 • p₂+k.2 • p₂ from by abel,
      show x+l.2 • p₂+k.2 • p₂+l.1 • p₁ = x+l.2 • p₂+l.1 • p₁+k.2 • p₂ from by abel,
      show x+(l.1 • p₁+l.2 • p₂) = x+l.2 • p₂+l.1 • p₁ from by abel]
    linear_combination h

theorem solve_two (hf : Holomorphic f) (hg : Holomorphic g) (e : Compatible p₁ p₂ f g) :
    ∃ H : E → ℂ, Holomorphic H ∧ (∀ x,H (x + p₁) - H x = f x) ∧
      ∀ x,H (x + p₂) - H x = g x := by
  obtain ⟨H,hH,j⟩ := (integratePair hf hg e).primitive
  refine ⟨H,hH,fun x => ?_,fun x => ?_⟩
  · simpa only [integratePair,segment_zero,segment_one,zero_smul,add_zero] using j (1,0) x
  simpa only [integratePair,segment_zero,segment_one,zero_add] using j (0,1) x

end ANNS.ChapterIII.Kazama.Toroidal
