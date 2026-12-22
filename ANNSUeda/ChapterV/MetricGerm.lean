module

public import ANNSUeda.ChapterV.MinimalMetric

/-! # ANNS V.4.4–5. Metrics on an arbitrary smaller open neighborhood of the support. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

variable {J : Type} {D : Divisor E Z J}
  {φ : J → X → WithBot ℝ}

namespace Divisor

variable (D : Divisor E Z J)

def restrict (ho : IsOpen U) (hz : Z ⊆ U) : Divisor E Z J where
  patch i := D.patch i ∩ U
  op i := (D.op i).inter ho
  cover := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover hx)
    exact mem_iUnion.mpr ⟨i,hi,hz hx⟩
  thin := D.thin
  eqn := D.eqn
  hol i := (D.hol i).mono inter_subset_left
  vanishes i x hx := D.vanishes i x hx.1
  unit := D.unit
  hol_unit i j := (D.hol_unit i j).mono fun _ h => ⟨h.1.1,h.2.1⟩
  nonzero i j x hx := D.nonzero i j x ⟨hx.1.1,hx.2.1⟩
  law i j k x hx := D.law i j k x ⟨⟨hx.1.1.1,hx.1.2.1⟩,hx.2.1⟩
  relation i j x hx := D.relation i j x ⟨hx.1.1,hx.2.1⟩

/-- Germ statement. Each comparison metric may be supplied on its own domain. -/
def MinimalNear : Prop :=
  ∀ (U : Set X) (ho : IsOpen U) (hz : Z ⊆ U),
    Minimal (D.restrict ho hz) ∧ NoFinite (D.restrict ho hz)

end Divisor

theorem Adapted.restrict (hr : Adapted D r) (ho : IsOpen U) (hz : Z ⊆ U) :
    Adapted (D.restrict ho hz) r := by
  intro x hx
  obtain ⟨i,K,hi,hK,he⟩ := hr x hx
  exact ⟨i,K,⟨hi,hz hx⟩,hK,he⟩

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem lemma_4_4_germ (hc : IsCompact Z) (hn : Z.Nonempty) (hr : Adapted D r)
    (ha : 0 < a) (h : BoundedTests E Z (power r a)) : D.MinimalNear :=
  fun _ ho hz => lemma_4_4 hc hn (hr.restrict ho hz) ha h

theorem remark_4_5_germ (hc : IsCompact Z) (hn : Z.Nonempty) (hr : Adapted D r)
    (ha : 1 < a) (h : BoundedTests E Z (logPower r a)) : D.MinimalNear :=
  fun _ ho hz => remark_4_5 hc hn (hr.restrict ho hz) ha h

end DiscWeights

end
end ANNS.ChapterV
