module

public import ANNS.ChapterIII.SiuAnalyticInputs

/-! # ANNS III.2.103. Intrinsic dimension test for a residual current, with the empty set of dimension minus infinity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

def Residual (S : Global h.chart.atlas) (n : ℕ) : Prop :=
  ∀ c : ℝ,0 < c → AnalyticSubset R (level S c) ∧
    dim (vanishing R (level S c)).object + 2 ≤ (n : Value)

theorem small_of_dim (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (ha : AnalyticSubset R A) (hd : dim (vanishing R A).object + 2 ≤ (n : Value)) :
    Modification.Small R A := by
  intro P hp
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  let y : (vanishing R A).base := ⟨x,(support_vanishing ha).ge (hp hx)⟩
  have hm : localDim (vanishing R A).object y + 2 ≤ (n : Value) :=
    (add_le_add_left (local_le _ y) _).trans hd
  rw [closed_germ,← Codimension.cast_inside (example_2_31_i h) ha (hp hx)] at hm
  have hk : Codimension.inside R A x + 2 ≤ n := by exact_mod_cast hm
  have hc := codim_mono (example_2_31_i h) P.property.1 ha hp hx
  rw [P.property.2.2 x hx,Codimension.atPoint,constant_ambient (h := h) a] at hc
  omega

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

theorem Residual.zero (he : Residual h S n) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (P : Component R) : divisorial h S P = 0 := by
  apply le_antisymm _ (divisorial_nonneg h a hn S P)
  by_contra! hp
  obtain ⟨ha,hd⟩ := he _ hp
  exact small_of_dim h a ha hd P ((weight_iff (number_nonneg a hn S)).mp le_rfl)

theorem residual_of_zero (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    {S : Global h.chart.atlas} (ha : AnalyticLevels R (currentNumber S)) (hz : ∀ P,divisorial h S P = 0) :
    Residual h S n := by
  intro c hc
  have hd := ha _ hc
  refine ⟨hd,residual_dim h a hd (level_interior a hn S hc) ?_⟩
  intro P hp
  exact hc.not_ge (((weight_iff (number_nonneg a hn S)).mpr hp).trans_eq (hz P))

theorem Residual.on_curve (he : Residual h S 1) (a : h.chart.atlas.Pure 1)
    (x : R.space) : currentNumber S x = 0 := by
  apply le_antisymm _ (number_nonneg a Nat.one_pos S x)
  by_contra! hp
  obtain ⟨ha,hd⟩ := he _ hp
  have ht := residual_curve h a ha (level_interior a Nat.one_pos S hp) (small_of_dim h a ha hd)
  exact (notMem_empty x) (ht.le (show currentNumber S x ≤ currentNumber S x from le_rfl))

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
