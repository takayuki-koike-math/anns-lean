module

public import Oka.NormalizeDescentConnected

/-! Globalize descent to bijections on arbitrary open sets. -/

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
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

theorem sections_injective (u : Grauert.Map B A j) (t : Function.Surjective j)
    (U : Opens X) : Function.Injective (pull u.ringMap U) := by
  intro a b e
  apply A.ext
  intro x
  obtain ⟨y,hy⟩ := t x.val
  let w : pre j U := ⟨y,show j y ∈ U by rw [hy]; exact x.property⟩
  have i (r : Coeff A.R U) : B.ev w (pull u.ringMap U r) = A.ev x r :=
    (u.ev r w).trans (congrArg (fun z : U => A.ev z r) (Subtype.ext hy))
  exact (i a).symm.trans ((congrArg (B.ev w) e).trans (i b))

/-- Descent at every point of a single open set suffices. -/
theorem sections_bijective (t : Function.Surjective j)
    (d : ∀ x ∈ U, DescendsAt u x) : Function.Bijective (pull u.ringMap U) := by
  refine ⟨sections_injective u t U,?_⟩
  choose v hv using t
  intro b
  let r := sectionFn B (pre j U) b
  have k (x : X) (hx : x ∈ U) (y : Y) (hy : j y = x) : Hol B y r :=
    sectionFn_hol b (show j y ∈ U by rwa [hy])
  have e (x : X) (hx : x ∈ U) : Hol A x (r ∘ v) := by
    obtain ⟨f,hf,w⟩ := d x hx r (k x hx)
    exact hf.congr (w.mono fun y i => i _ (hv y))
  obtain ⟨a,h⟩ := Normalize.glue e
  refine ⟨a,?_⟩
  apply B.ext
  intro y
  rw [u.ev,h]
  exact ((d _ y.property).constant (k _ y.property) (hv _) rfl).trans
    (sectionFn_apply b y.property)
end Oka.Grauert.Normalize
