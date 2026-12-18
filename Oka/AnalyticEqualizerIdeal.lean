module

public import Oka.AnalyticGermPull

/-! The equation ideal of two holomorphic maps without choosing coordinates or applying a radical. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEqualizer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {x : X} {y : Y} {I : Type}
variable {j k : TopCat.of X ⟶ TopCat.of Y} (g : Map A B j) (h : Map A B k)

/-- All differences of pullbacks of the same holomorphic function germ at
a coincidence point. Away from the equalizer the ideal is the unit ideal. -/
def equations (_g : Map A B j) (_h : Map A B k) (x : X) : Ideal (stalk A.R x) :=
  if j x = k x then
    Ideal.span {s | ∃ f : Y → ℂ, Hol B (k x) f ∧
      Rep A s (fun z => f (j z) - f (k z))}
  else ⊤

theorem away (t : j x ≠ k x) : equations g h x = ⊤ := by simp [equations,t]

theorem le_iff (t : j x = k x) (L : Ideal (stalk A.R x)) :
    equations g h x ≤ L ↔
      ∀ (f : Y → ℂ) (r : stalk B.R (j x)) (s : stalk B.R (k x)),
        Rep B r f → Rep B s f → onStalk g x r - onStalk h x s ∈ L := by
  rw [equations,ite_eq_left t,Ideal.span_le]
  constructor
  · intro H f r s hr hs
    exact H ⟨f,hs.hol,(hr.pull g).sub (hs.pull h)⟩
  · rintro H z ⟨f,hf,hz⟩
    obtain ⟨r,hr⟩ := of_hol (show Hol B (j x) f from t.symm ▸ hf)
    obtain ⟨s,hs⟩ := of_hol hf
    rw [hz.unique ((hr.pull g).sub (hs.pull h))]
    exact H f r s hr hs

theorem to_ker {R : Type} [Ring R] (t : j x = k x) (φ : stalk A.R x →+* R) :
    equations g h x ≤ RingHom.ker φ ↔
      ∀ (f : Y → ℂ) (r : stalk B.R (j x)) (s : stalk B.R (k x)),
        Rep B r f → Rep B s f → φ (onStalk g x r) = φ (onStalk h x s) := by
  simp only [le_iff g h t,RingHom.mem_ker,map_sub,sub_eq_zero]

theorem proper_iff : equations g h x ≠ ⊤ ↔ j x = k x := by
  constructor
  · exact fun l => Classical.byContradiction fun t => l (away g h t)
  · intro t ht
    have l : equations g h x ≤ RingHom.ker (StalkRing.eval A.trivialThickening x) :=
      (to_ker g h t _).mpr fun f _ _ hr hs =>
        (hr.pull g).eval.trans ((congrArg f t).trans (hs.pull h).eval.symm)
    have e := RingHom.mem_ker.mp (l (show (1 : stalk A.R x) ∈ equations g h x by
      rw [ht]; trivial))
    rw [map_one] at e
    exact one_ne_zero e
end Oka.Grauert.AnalyticEqualizer
