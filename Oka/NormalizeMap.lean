module

public import Oka.NormalizeSheafGerms
public import Oka.HolomorphicDirect

/-! The holomorphic projection and the inverse germ on the regular locus. -/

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

def ofHol {j : TopCat.of X ⟶ TopCat.of Y}
    (h : ∀ (x : X) (f : Y → ℂ), Hol B (j x) f → Hol A x (f ∘ j)) : Grauert.Map A B j := by
  apply Grauert.Map.ofPull
  intro D s
  obtain ⟨t,e⟩ := Normalize.glue (A := A) (U := pre j D)
    (f := sectionFn B D s ∘ j) (fun x hx => h x _ (sectionFn_hol s hx))
  exact ⟨t,fun x => (e x).trans (sectionFn_apply s x.property)⟩

theorem pull_hol {j : TopCat.of X ⟶ TopCat.of Y} (g : Grauert.Map A B j)
    {b : Y → ℂ} (h : Hol B (j p) b) : Hol A p (b ∘ j) := by
  obtain ⟨D,hp,s,e⟩ := h
  exact ⟨pre j D,hp,pull g.ringMap D s,fun x => (g.ev s x).trans (e _)⟩

/-- The finite projection as a morphism of spaces with functions. -/
def projectionMap (A : Functions X) : Grauert.Map (functions A) A (projection A) :=
  ofHol fun _ _ h => hol_base h

theorem hol_lift (a : Atlas A) {b : Branch A → ℂ} (h : Hol (functions A) w b)
    (e : w.base ∈ reg A) : Hol A w.base (b ∘ lift a) := by
  obtain ⟨f,hf,t⟩ := hol_iff.mp h
  have u : Tendsto (lift a) (𝓝 w.base) (𝓝 w) := by
    have u := (continuous_lift a e).tendsto
    rwa [regular_unique a e] at u
  apply (hf.hol e).congr
  filter_upwards [u.eventually t,hf.near,(open_reg A).mem_nhds e] with x hx hy hreg
  exact (hx.trans (lift_val a hreg hy)).symm
end Oka.Grauert.Normalize
