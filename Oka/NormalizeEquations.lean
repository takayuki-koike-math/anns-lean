module

public import Oka.NormalizeNearValues

/-! Equations in the original local coordinates with a denominator nonzero on a dense open set. -/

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

/-- Equations for all the branch values of a fixed tuple. The denominator
has dense nonvanishing locus near the point. -/
def Equations (A : Functions X) (u : X → V) (G : I → X → ℂ)
    (d : V → ℂ) (F : I → V → ℂ) (p : X) : Prop :=
  AnalyticAt ℂ d (u p) ∧ (∀ i, AnalyticAt ℂ (F i) (u p)) ∧
    ∀ᶠ x in 𝓝 p, x ∈ closure {y | d (u y) ≠ 0} ∧
      ∀ z : Branch A, z.base = x → ∀ i, F i (u x) = d (u x) * z.val (G i)

theorem Param.equations (m : Param A Z u v p) (a : Atlas A) (h : ∀ i, Weak A p (G i)) :
    ∃ (d : V → ℂ) (F : I → V → ℂ), Equations A u G d F p := by
  obtain ⟨c,hc⟩ := denominator a p
  obtain ⟨d,hd,e⟩ := (m.represent c).mp hc.self_of_nhds.hol
  choose f hf ef using fun i => hc.self_of_nhds.values (h i)
  choose F hF eF using fun i => (m.represent _).mp (hf i)
  have t : ∀ᶠ x in 𝓝 p, x ∈ closure {y | c y ≠ 0} →
      x ∈ closure {y | d (u y) ≠ 0} :=
    closure_near_mono (e.mono fun x hx i => show d (u x) ≠ 0 from fun h => i (hx.trans h))
  refine ⟨d,F,hd,hF,?_⟩
  filter_upwards [hc,t,e,eventually_all.mpr ef,eventually_all.mpr eF] with x r s k j l
  exact ⟨s r.dense,fun z hz i =>
    (l i).symm.trans ((j i z hz).trans (congrArg (fun y => y * z.val (G i)) k))⟩

omit [Fintype I]

theorem Equations.dense {d : V → ℂ} {F : I → V → ℂ} (e : Equations A u G d F p) :
    p ∈ closure {y | d (u y) ≠ 0} := e.2.2.self_of_nhds.1

theorem Equations.at_branch {d : V → ℂ} {F : I → V → ℂ} (e : Equations A u G d F p)
    (hw : w.base = p) (i : I) : F i (u p) = d (u p) * w.val (G i) :=
  e.2.2.self_of_nhds.2 w hw i
end Oka.Grauert.Normalize
