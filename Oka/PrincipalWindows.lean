module

public import Oka.PrincipalFormalFunctions

/-! Simultaneous stabilization in every degree and at every infinitesimal order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)


include a b hf hM

theorem uniform_stop :
    ∃ k : ℕ, ∀ q : ℕ, Stops D c (Parameter.image u M q) p z k := by
  obtain ⟨V,r,hv,hr⟩ := grauert_support_vanishing u a b hf p
  choose k hk using fun i => stable c D b p z (grauert_on_support u a b hf hM i).1
  refine ⟨(Finset.range r).sup k,fun i => ?_⟩
  by_cases hi : i < r
  · exact Stops.mono z c p (L := Parameter.image u M i) (d := k i) (hk i)
      (Finset.le_sup (Finset.mem_range.mpr hi))
  · have h : p ∉ moduleSupport (Parameter.image u M i) :=
      fun h => h ⟨V,hv,hr Subset.rfl hM i (le_of_not_gt hi)⟩
    exact fun _ _ _ => (off_stalk c p h).elim _ _

theorem uniform_window :
    ∃ d k : ℕ, ∀ q : ℕ,
      Tower.ProKernel (adicMap u M z q c p) (reductions D c (Parameter.image u M q) p z) d ∧
      ∀ l ≥ k, ∀ n : ℕ,
        (images u M z q c p (d+l) n).range = (adicMap u M z q c p n).range := by
  obtain ⟨d,hd⟩ := onto_eventually u M z c p a hf hM
  have e := coherent T M (pull u.σ ⊤ (z^d)) hM
  have hs : ProperSupport f (power u M (z^d)) := hf.mono (support T M _)
  obtain ⟨k,hk⟩ := uniform_stop u (power u M (z^d)) z c p a b hs e
  exact ⟨d,k,fun q => ⟨pro_kernel u M z q c p hd,fun _ h =>
    range_at u M z q c p hd (Stops.mono z c p (hk (q+1)) h)⟩⟩

end Oka.Grauert.Principal
