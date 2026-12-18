module

public import Oka.NormalizeDescentChart
public import Oka.NormalizeTheorem

/-! Recognizing a normalization with local holomorphic inverse representatives over regular points. -/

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

/-- A representative of a holomorphic inverse near a point of the target.
Only the inverse equations and pullbacks of scalar germs are used. -/
def HasInverseAt (_ : Grauert.Map B A j) (p : X) : Prop :=
  ∃ t : X → Y, j (t p) = p ∧
    (∀ᶠ x in 𝓝 p, ∀ y, j y = x → t x = y) ∧
    (∀ r, Hol B (t p) r → Hol A p (r ∘ t))

theorem HasInverseAt.descends (e : HasInverseAt u p) : DescendsAt u p := by
  obtain ⟨t,ht,k,i⟩ := e
  intro r hr
  refine ⟨r ∘ t,i r (hr _ ht),?_⟩
  exact k.mono fun _ h y hy => congrArg r (h y hy)

theorem normalization_of_inverse [T2Space X] [LocallyCompactSpace X] [T2Space Y] [NormalSpace Y]
    (a : Atlas A) (b : Atlas B) (u : Grauert.Map B A j) (n : Normal B)
    (c : IsProperMap j) (s : Function.Surjective j) (k : FiniteOver j)
    (d : Dense (j ⁻¹' reg A)) (i : ∀ x ∈ reg A, HasInverseAt u x) :
    IsNormalization u where
  target := a
  source := b
  normal := n
  proper := c
  onto := s
  finite := k
  dense := d
  regular := chart_of_descent (u := u) s c (fun x hx => (i x hx).descends) (fun x _ => k.finite x)
end Oka.Grauert.Normalize
