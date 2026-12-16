module

public import Oka.ConvexSection

/-! Control by a holomorphic representative on an ambient polydisc. Fibres of the tuple may have positive dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

structure Window (A : Functions X) where
  I : Type
  finite : Fintype I
  f : X → I → ℂ
  G : Opens (I → ℂ)
  D : Opens (I → ℂ)
  K : Set (I → ℂ)
  compact : IsCompact K
  convex : _root_.Convex ℝ K
  small : (G : Set (I → ℂ)) ⊆ K
  room : K ⊆ D
  inner : Opens X
  outer : Opens X
  inc : inner ≤ outer
  image : MapsTo f inner G
  rep : ∀ t, Hol A outer t → ∃ h : (I → ℂ) → ℂ, AnalyticOnNhd ℂ h D ∧
    ∀ x ∈ outer, t x = h (f x)
  calculus : ∀ h : (I → ℂ) → ℂ, AnalyticOnNhd ℂ h G → Hol A inner (h ∘ f)

namespace Window
variable (P : Window A)

instance : Fintype P.I := P.finite
abbrev E := P.I → ℂ
abbrev Hinf := BoundedHolomorphic P.G
def z (x : P.inner) : P.G := ⟨P.f x,P.image x.property⟩

def Lift (t : X → ℂ) (r : ℝ) : Prop :=
  ∃ h : P.E → ℂ, AnalyticOnNhd ℂ h P.G ∧ (∀ z ∈ P.G, ‖h z‖ ≤ r) ∧
    ∀ x ∈ P.inner, t x = h (P.f x)

def Reach (U : Opens X) : Prop :=
  ∃ L : Set P.E, IsCompact L ∧ ∀ h : P.E → ℂ, AnalyticOnNhd ℂ h L → Hol A U (h ∘ P.f)

theorem approx (k : P.Reach U) (s : X → ℂ) (hs : Hol A P.outer s)
    {ε : ℝ} (he : 0 < ε) : ∃ t, Hol A U t ∧ P.Lift (fun x => t x - s x) ε := by
  obtain ⟨L,hL,h⟩ := k
  obtain ⟨f,hf,e⟩ := P.rep s hs
  obtain ⟨g,hg,d⟩ := runge P.compact P.convex (P.compact.union hL) (hf.mono P.room) he
  refine ⟨g ∘ P.f,h g (hg.mono subset_union_right),fun z => g z - f z,
    (hg.mono (P.small.trans subset_union_left)).sub (hf.mono (P.small.trans P.room)),?_,?_⟩
  · intro z hz
    rw [norm_sub_rev]
    exact (d z (P.small hz)).le
  · intro x hx
    exact congrArg (g (P.f x) - ·) (e x (P.inc hx))

variable {P} {s t : X → ℂ} {r b : ℝ}

theorem Lift.mono (h : P.Lift s r) (k : r ≤ b) : P.Lift s b := by
  obtain ⟨f,hf,d,e⟩ := h
  exact ⟨f,hf,fun z hz => (d z hz).trans k,e⟩

theorem Lift.bound (h : P.Lift s r) (hx : x ∈ P.inner) : ‖s x‖ ≤ r := by
  obtain ⟨f,hf,d,e⟩ := h
  rw [e x hx]
  exact d _ (P.image hx)

theorem Lift.congr (h : P.Lift s r) (k : EqOn s t P.inner) : P.Lift t r := by
  obtain ⟨f,hf,d,e⟩ := h
  exact ⟨f,hf,d,fun x hx => (k hx).symm.trans (e x hx)⟩

theorem Lift.hol (h : P.Lift s r) : Hol A P.inner s := by
  obtain ⟨f,hf,_,e⟩ := h
  exact (P.calculus f hf).congr (fun x hx => (e x hx).symm)

end Window
end Oka.Grauert.Convexity
