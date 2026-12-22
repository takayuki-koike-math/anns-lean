module

public import ANNS.ChapterIII.OhsawaSubmersion

/-! # ANNS III.2.192. Uniform local constants on a compact parameter space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {T : E → F} {L : E → ℝ} {w : E}

theorem uniform_near {P : ℝ → X → Prop} (k : IsCompact K)
    (inc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ x, P a x → P b x)
    (h : ∀ x ∈ K, ∃ a, 0 ≤ a ∧ ∀ᶠ y in 𝓝 x, P a y) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P a y := by
  let U (a : ℝ) := interior {x : X | 0 ≤ a ∧ P a x}
  have m : Monotone U := fun a b l => interior_mono
    fun x u => ⟨u.1.trans l,inc a b u.1 l x u.2⟩
  have v : K ⊆ ⋃ a, U a := by
    intro x hx
    obtain ⟨a,p,e⟩ := h x hx
    exact mem_iUnion.mpr ⟨a,mem_interior_iff_mem_nhds.mpr (e.mono fun _ u => ⟨p,u⟩)⟩
  obtain ⟨a,j⟩ := k.elim_directed_cover U (fun _ => isOpen_interior) v m.directed_le
  refine ⟨max 0 a,le_max_left _ _,fun x hx => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (m (le_max_right 0 a) (j hx))] with y hy
  exact hy.2

theorem tube {Y : Type} [TopologicalSpace Y] {S : Set Y} {P : X → Y → Prop}
    (k : IsCompact S) (h : ∀ y ∈ S, ∀ᶠ z in 𝓝 (x,y), P z.1 z.2) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ S, P u y := by
  have a : {x} ×ˢ S ⊆ interior {p : X × Y | P p.1 p.2} := by
    rintro ⟨z,y⟩ ⟨(hz : z = x),hy⟩
    subst z
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,V,o,_,r,s,t⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior a
  filter_upwards [o.mem_nhds (r (mem_singleton _))] with u hu
  exact fun y hy => interior_subset (t (show (u,y) ∈ U ×ˢ V from ⟨hu,s hy⟩))

theorem uniform_tube {Y : Type} [TopologicalSpace Y] {S : Set Y} {P : ℝ → X × Y → Prop}
    (k : IsCompact S) (inc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ p, P a p → P b p)
    (h : ∀ y ∈ S, ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ z in 𝓝 (x,y), P a z) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ u in 𝓝 x, ∀ y ∈ S, P a (u,y) := by
  obtain ⟨a,m,u⟩ := uniform_near ((isCompact_singleton (x:=x)).prod k) inc (by
    rintro ⟨z,y⟩ ⟨(hz : z = x),hy⟩
    subst z
    exact h y hy)
  exact ⟨a,m,tube (P:=fun u y => P a (u,y)) k
    (fun y hy => u (x,y) ⟨mem_singleton _,hy⟩)⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
