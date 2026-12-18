module

public import Oka.AnalyticFiltrationExtension

/-! The complement of a proper analytic subset in an irreducible analytic set is connected. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}

theorem constant_off (r : Irreducible X.A univ) (a : AnalyticSubset X.A F)
    (t : ∀ x ∉ F, ∀ᶠ z in 𝓝 x, H z = H x) {x y : X} (hx : x ∉ F) (hy : y ∉ F) :
    H x = H y := by
  have d : Dense Fᶜ := by
    have e := r.dense X.atlas (analytic_univ X.A) a (fun b => hx (b (mem_univ x)))
    rw [show (univ : Set X) \ F = Fᶜ from Set.ext fun _ => and_iff_right trivial] at e
    exact dense_iff_closure_eq.mpr e
  obtain ⟨D,b,w⟩ := analytic_test a d t (fun k => k = H y)
  have j : (univ : Set X) ⊆ D := by
    apply r.identity X.atlas (analytic_univ X.A) b (mem_univ y)
    filter_upwards [t y hy,a.closed.isOpen_compl.mem_nhds hy] with z e h _
    exact (w z h).mpr e
  exact (w x hx).mp (j (mem_univ x))

theorem constant_on (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (b : AnalyticSubset X.A F) (t : ∀ x ∈ E \ F, ∀ᶠ z in 𝓝 x, z ∈ E \ F → H z = H x)
    {x y : X} (hx : x ∈ E \ F) (hy : y ∈ E \ F) : H x = H y := by
  obtain ⟨Z,i,c,e,_⟩ := Constructible.reduced_realization a
  have g := Constructible.irreducible_of_range c e r
  have l : ∀ z ∉ i.base ⁻¹' F, ∀ᶠ w in 𝓝 z, H (i.base w) = H (i.base z) := by
    intro z u
    have v (w : Z) : i.base w ∈ E := e ▸ mem_range_self w
    filter_upwards [i.base.hom.continuous.continuousAt.eventually (t _ ⟨v z,u⟩),
      (analytic_preimage i.hol b).closed.isOpen_compl.mem_nhds u] with w f h
    exact f ⟨v w,h⟩
  obtain ⟨z,rfl⟩ := e.ge hx.1
  obtain ⟨w,rfl⟩ := e.ge hy.1
  exact constant_off (H := H ∘ i.base) g (analytic_preimage i.hol b) l (x := z) (y := w)
    hx.2 hy.2

theorem preconnected (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (b : AnalyticSubset X.A F) : _root_.IsPreconnected (E \ F) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V o p i k
  have t : ∀ x ∈ E \ F, ∀ᶠ z in 𝓝 x, z ∈ E \ F → (z ∈ U) = (x ∈ U) := by
    have j (x) (h : x ∈ E \ F) (v : x ∈ V) : x ∉ U :=
      fun u => (notMem_empty x) (k ▸ (show x ∈ (E \ F) ∩ (U ∩ V) from ⟨h,u,v⟩))
    intro x hx
    rcases i hx with u | v
    · filter_upwards [o.mem_nhds u] with z w _
      exact propext (iff_of_true w u)
    filter_upwards [p.mem_nhds v] with z w h
    exact propext (iff_of_false (j z h w) (j x hx v))
  by_cases w : (E \ F) ⊆ U
  · exact Or.inl w
  obtain ⟨x,hx,u⟩ := not_subset.mp w
  exact Or.inr fun y hy => (i hy).resolve_left fun h =>
    u ((constant_on (H := fun z => z ∈ U) a r b t hy hx) ▸ h)

theorem connected (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (b : AnalyticSubset X.A F) (u : ¬ E ⊆ F) : _root_.IsConnected (E \ F) :=
  ⟨not_subset.mp u,preconnected a r b⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
