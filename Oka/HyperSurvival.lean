module

public import Oka.HyperSupportMaps

/-! Isolation is tested at just one point of the second page. The resulting equality of support germs persists to the limit. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} R))
open scoped Topology
open Pages
variable {x : X} {p q : ℤ}

def IsolatedAt (i j : ℤ) (w : X) : Prop :=
  ∀ r : ℤ, 2 ≤ r → w ∉ moduleSupport ((E.page 2).X (i-r,j+r-1)) ∧
    w ∉ moduleSupport ((E.page 2).X (i+r,j+1-r))

theorem isolated_germ (h : IsolatedAt E p q x) (r : ℤ) (hr : 2 ≤ r) :
    ∀ᶠ y in 𝓝 x, y ∈ moduleSupport ((E.page 2).X (p,q)) →
      y ∈ moduleSupport ((E.page r hr).X (p,q)) := by
  induction r using Int.inductionOn' (b := 2) with
  | zero => exact Eventually.of_forall fun _ e => e
  | succ r l ih =>
    have u : x ∉ moduleSupport ((E.page r l).X (p-r,q+r-1)) :=
      fun e => (h r l).1 (page_support E r l _ e)
    have v : x ∉ moduleSupport ((E.page r l).X (p+r,q+1-r)) :=
      fun e => (h r l).2 (page_support E r l _ e)
    rw [Locality.support_iso (nextHomology E r l p q)]
    filter_upwards [ih l,(support_closed _).isOpen_compl.eventually_mem u,
      (support_closed _).isOpen_compl.eventually_mem v] with _ t g f e
    exact survives (around E r l p q) g f (t e)
  | pred r l _ => omega

variable {E} {a n : ℤ} {A : SheafOfModules.{0} R} (c : Convergence E a n A)

theorem grade_germ (h : IsolatedAt E (n-q) q x) :
    ∀ᶠ y in 𝓝 x, y ∈ moduleSupport ((E.page 2).X (n-q,q)) ↔ y ∈ moduleSupport (c.gr q) := by
  let r := max 2 (max (q-a+2) (n-q+1))
  have b := isolated_germ E h r (by omega)
  rw [Locality.support_iso (c.stable r q (by omega) (by omega) (by omega))] at b
  exact b.mono fun _ t => ⟨t,fun e => grade_support c q e⟩

include c in
theorem survival (h : IsolatedAt E (n-q) q x) :
    ∀ᶠ y in 𝓝 x, y ∈ moduleSupport ((E.page 2).X (n-q,q)) → y ∈ moduleSupport A :=
  (grade_germ c h).mono fun _ t e => grade_total c q (t.mp e)
end Oka.Grauert.Hyper
