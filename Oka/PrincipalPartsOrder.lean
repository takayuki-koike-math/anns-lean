module

public import Oka.PrincipalPartsFinite
public import Oka.AnalyticSetsIdentity

/-! Generic minima and analytic increasing conditions for a partially ordered invariant with finite image on compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {X : AnalyticSpace} {E : Set X}

structure AnalyticOrder {α : Type} [PartialOrder α] (H : X → α) : Prop where
  finite : ∀ {L : Set X}, IsCompact L → (H '' L).Finite
  above : ∀ x, AnalyticSubset X.A {z | H x ≤ H z}

variable {α : Type} [PartialOrder α] {H : X → α}

theorem Profile.order {B : X → ℕ → ℕ} (a : Profile (X := X) B) :
    AnalyticOrder (X := X) B :=
  ⟨fun c => a.finite c,fun _ => a.levels.above _⟩

theorem AnalyticOrder.increasing (a : AnalyticOrder (X := X) H) (P : α → Prop)
    (p : Monotone P) : AnalyticSubset X.A {x | P (H x)} := by
  apply analytic_iff_equations.mpr
  intro x
  obtain ⟨L,c,u⟩ := exists_compact_mem_nhds x
  let F := {b ∈ H '' L | P b}
  let G (b : α) := {z | b ≤ H z}
  have f : F.Finite := (a.finite c).subset fun _ h => h.1
  have w : AnalyticSubset X.A (⋃₀ (G '' F)) := by
    apply AnalyticSets.finite_union (f.image G)
    rintro _ ⟨b,w,rfl⟩
    obtain ⟨y,_,rfl⟩ := w.1
    exact a.above y
  apply (analytic_iff_equations.mp w x).congr
  filter_upwards [u] with z h
  constructor
  · rintro ⟨_,⟨b,l,rfl⟩,t⟩
    exact p (show b ≤ H z from t) l.2
  exact fun t => ⟨G (H z),⟨H z,⟨⟨z,h,rfl⟩,t⟩,rfl⟩,le_refl (H z)⟩

theorem AnalyticOrder.excess (a : AnalyticOrder (X := X) H) (b : α) :
    AnalyticSubset X.A {z | ¬ H z ≤ b} :=
  a.increasing (fun c => ¬ c ≤ b) (fun _ _ l t e => t (l.trans e))

theorem AnalyticOrder.upper (a : AnalyticOrder (X := X) H) (x : X) :
    ∀ᶠ z in 𝓝 x, H z ≤ H x := by
  have e : IsOpen {z | H z ≤ H x} := by
    simpa only [Set.compl_ofPred,not_not] using (a.excess (H x)).closed.isOpen_compl
  exact e.mem_nhds (show x ∈ _ from le_refl (H x))

theorem AnalyticOrder.minimum (a : AnalyticOrder (X := X) H)
    (h : AnalyticSubset X.A E) (r : AnalyticSets.Irreducible X.A E) :
    ∃ z ∈ E, ∀ x ∈ E, H z ≤ H x := by
  obtain ⟨x,hx⟩ := r.1
  obtain ⟨L,c,u⟩ := exists_compact_mem_nhds x
  have f : (H '' (E ∩ interior L)).Finite :=
    (a.finite c).subset (image_mono (inter_subset_right.trans interior_subset))
  obtain ⟨b,hb,l⟩ := f.exists_minimal ⟨H x,x,⟨hx,mem_interior_iff_mem_nhds.mpr u⟩,rfl⟩
  obtain ⟨z,⟨t,w⟩,rfl⟩ := hb
  refine ⟨z,t,?_⟩
  have i : E ⊆ {y | H z ≤ H y} := by
    apply r.identity X.atlas h (a.above z) t
    filter_upwards [isOpen_interior.mem_nhds w,a.upper z] with y j k v
    exact l ⟨y,⟨v,j⟩,rfl⟩ k
  exact fun _ v => i v

theorem AnalyticOrder.generic (a : AnalyticOrder (X := X) H)
    (h : AnalyticSubset X.A E) (r : AnalyticSets.Irreducible X.A E) :
    ∃ (b : α) (F : Set X), AnalyticSubset X.A F ∧ F ⊆ E ∧ closure (E \ F) = E ∧
      (∀ x ∈ E, b ≤ H x) ∧ ∀ x ∈ E, H x = b ↔ x ∉ F := by
  obtain ⟨z,t,l⟩ := a.minimum h r
  let F := E ∩ {x | ¬ H x ≤ H z}
  have w := AnalyticSets.inter h (a.excess (H z))
  have u : ¬ E ⊆ F := fun i => (i t).2 le_rfl
  refine ⟨H z,F,w,inter_subset_left,r.dense X.atlas h w u,l,?_⟩
  exact fun x hx => ⟨fun e i => i.2 e.le,
    fun i => le_antisymm (Classical.byContradiction fun j => i ⟨hx,j⟩) (l x hx)⟩
end Oka.Grauert.AnalyticSpace.PrincipalParts
