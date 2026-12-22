module

public import ANNS.ChapterIII.CompactMollification
public import ANNS.ChapterIII.StrictRegularizedMax

/-! # ANNS §2.10. Smooth strict functions and a maximum with exact matching outside the transition strip -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Smoothing

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Mollifier ANNS
variable {U V K : Set (H n)} {x : H n} {r c d b : ℝ} {f g : H n → ℝ}

structure Good (V : Set (H n)) (f : H n → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f V
  strict : Strict.StrictOn V (Plane.ofReal f)

theorem Good.mono (q : Good V f) (i : U ⊆ V) : Good U f :=
  ⟨q.smooth.mono i,fun _ h => q.strict _ (i h)⟩

theorem good_local (q : ∀ x ∈ U, ∃ V : Set (H n), IsOpen V ∧ x ∈ V ∧
    ∃ g : H n → ℝ, Good V g ∧ f =ᶠ[𝓝 x] g) : Good U f := by
  constructor
  · intro x hx
    obtain ⟨V,o,t,g,k,e⟩ := q x hx
    exact ((k.smooth.contDiffAt (o.mem_nhds t)).congr_of_eventuallyEq e).contDiffWithinAt
  · intro x hx
    obtain ⟨V,_,t,g,k,e⟩ := q x hx
    exact (k.strict x t).congr (e.symm.fun_comp (fun a : ℝ => (a : WithBot ℝ)))

theorem square_good (V : Set (H n)) : Good V Strict.square :=
  ⟨Strict.smooth_square.contDiffOn,Strict.strict_square _⟩

def rising (g : H n → ℝ) (r b : ℝ) (x : H n) := r * (g x - b) + Strict.square x

theorem rising_good (o : IsOpen V) (s : ContDiffOn ℝ ∞ g V)
    (p : Psh V (Plane.ofReal g)) (t : 0 < r) (b : ℝ) : Good V (rising g r b) := by
  refine ⟨(contDiffOn_const.mul (s.sub contDiffOn_const)).add Strict.smooth_square.contDiffOn,?_⟩
  have d : Psh V (Plane.ofReal (fun x => r * (g x - b))) := by
    have a := (p.add (constant V ((-b : ℝ) : WithBot ℝ)) o).scale_pos t o
    apply a.congr o
    intro x _
    simp only [Function.comp_apply,Pi.add_apply,Plane.ofReal,← WithBot.coe_add,sub_eq_add_neg]
    rfl
  have e := Strict.shift_real (fun x => r * (g x - b)) Strict.square
  change Strict.StrictOn V (Plane.ofReal ((fun x => r * (g x - b)) + Strict.square))
  rw [← e]
  exact fun x hx => (Strict.strict_square V x hx).add d o hx

def kernelOne : RegularizedMax.Kernel 1 := RegularizedMax.standardProfile.toKernel one_pos

def blend (f g : H n → ℝ) (x : H n) := kernelOne.regularized (f x,g x)

theorem blend_good (o : IsOpen V) (a : Good V f) (b : Good V g) : Good V (blend f g) :=
  ⟨kernelOne.contDiff_regularized.comp_contDiffOn (a.smooth.prodMk b.smooth),
    Chain.example_4_9 kernelOne o (a.smooth.of_le (by simp)) (b.smooth.of_le (by simp))
      a.strict b.strict⟩

theorem le_blend (x : H n) : f x ≤ blend f g x :=
  (le_max_left _ _).trans (kernelOne.max_le_regularized (f x,g x))

theorem blend_left (a : 2 < f x - g x) : blend f g x = f x :=
  kernelOne.regularized_eq_fst (s := (f x,g x)) (by simpa using a)

theorem blend_right (a : 2 < g x - f x) : blend f g x = g x :=
  kernelOne.regularized_eq_snd (s := (f x,g x)) (by simpa using a)

end ANNS.ChapterIII.Cartan.Smoothing

