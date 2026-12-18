module

public import Oka.NormalizeNormal
public import Oka.NormalizeRational

/-! Uniform identities for values of a branch above all nearby points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

theorem values_agree (h : Weak A p f) (e : f =ᶠ[𝓝[reg A] p] g) :
    ∀ᶠ x in 𝓝 p, ∀ z : Branch A, z.base = x → z.val f = z.val g := by
  filter_upwards [h.near,(eventually_nhdsWithin_iff.mp e).eventually_nhds] with x hx he z hz
  subst x
  exact z.eval_congr hx (eventually_nhdsWithin_iff.mpr he)

theorem Clears.values {d : X → ℂ} (t : Clears A p d) (h : Weak A p f) :
    ∃ g, Hol A p g ∧
      ∀ᶠ x in 𝓝 p, ∀ z : Branch A, z.base = x → g x = d x * z.val f := by
  obtain ⟨g,hg,e⟩ := t.divide f h
  refine ⟨g,hg,?_⟩
  filter_upwards [values_agree hg.weak e,hg.near,t.hol.near,h.near] with x k r s j z hz
  subst x
  rw [← z.eval_hol r,k z rfl,z.eval_mul s.weak j,z.eval_hol s]

theorem Frame.values (t : Frame A G p) (h : Weak A p f) :
    ∃ a : I → X → ℂ, (∀ i, Hol A p (a i)) ∧
      ∀ᶠ x in 𝓝 p, ∀ z : Branch A, z.base = x → z.val f = ∑ i, a i x * z.val (G i) := by
  obtain ⟨a,ha,e⟩ := t.span f h
  refine ⟨a,ha,?_⟩
  filter_upwards [values_agree h e,eventually_all.mpr fun i => (ha i).near,
    eventually_all.mpr fun i => (t.weak i).near] with x j r s z hz
  subst x
  rw [j z rfl]
  refine (z.eval_sum Finset.univ (fun i => a i * G i)
    (fun i _ => (r i).weak.mul (s i))).trans ?_
  exact Finset.sum_congr rfl fun i _ => by rw [z.eval_mul (r i).weak (s i),z.eval_hol (r i)]
end Oka.Grauert.Normalize
