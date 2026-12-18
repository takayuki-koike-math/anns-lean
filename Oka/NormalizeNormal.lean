module

public import Oka.NormalizeContinuous

/-! Normality by weak holomorphic extension, with uniqueness as a germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {b c : Branch A → ℂ}

/-- Normality in the weak holomorphic extension formulation. -/
def Normal (A : Functions X) : Prop :=
  ∀ p f, Weak A p f → ∃ g, Hol A p g ∧ f =ᶠ[𝓝[reg A] p] g

theorem weak_extension [T2Space X] (a : Atlas A)
    (h : Weak (functions A) w b) :
    ∃ c, Hol (functions A) w c ∧ b =ᶠ[𝓝[reg (functions A)] w] c := by
  obtain ⟨C,hC,t⟩ := h
  have k : BoundedHol A w b :=
    ⟨C,hC,t.mono fun _ e h => e (lift_regular a h)⟩
  obtain ⟨c,hc,e⟩ := k.extend a
  refine ⟨c,hc,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [t,hc.near,(eventually_nhdsWithin_iff.mp e).eventually_nhds] with z hz s eq hr
  exact agree_at a (hz hr).1.continuousAt s.continuousAt (eventually_nhdsWithin_iff.mpr eq)

theorem normal [T2Space X] (a : Atlas A) : Normal (functions A) :=
  fun _ _ => weak_extension a

theorem unique_extension (a : Atlas A)
    (hb : Hol (functions A) w b) (hc : Hol (functions A) w c)
    (e : b =ᶠ[𝓝[reg (functions A)] w] c) : b =ᶠ[𝓝 w] c :=
  agree_near a (hb.near.mono fun _ t => t.continuousAt)
    (hc.near.mono fun _ t => t.continuousAt)
    (e.filter_mono (nhdsWithin_mono _ (fun _ h => lift_regular a h)))
end Oka.Grauert.Normalize
