module

public import ANNS.ChapterIII.QuotientNullstellensatz
public import ANNS.ChapterIII.ChartZeros

/-! # ANNS III.2.37. The local power criterion on a general complex space -/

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

theorem germ_radical (hR : IsComplexSpace R) (s : Fin m → Sections R.space U)
    (hx : x ∈ U) (t : Sections R.space U)
    (h : germAt R hx t ∈ (vanishing R (ZeroSet (R := R) s)).atPoint x) :
    germAt R hx t ∈ (Ideal.span (Set.range fun i ↦ germAt R hx (s i))).radical := by
  obtain ⟨d,Ω,n,g,b,hi,⟨p,rfl⟩,hb,f,hf⟩ :=
    IteratedQuotient.presentation hR (U := U) (Fin.cons t s) x hx
  rw [← open_power b hb s t p]
  refine quotient_radical Ω g (fun i ↦ f i.succ) (f 0)
    (fun i ↦ ClosedChart.pull b hb (s i)) (ClosedChart.pull b hb t) ?_ ?_ p
    (pull_vanishing b hb s t p h)
  · intro i
    simpa only [Fin.cons_succ] using hf i.succ
  exact hf 0

theorem vanish_equations (s : Fin m → Sections R.space U) (hx : x ∈ U) :
    Ideal.span (Set.range fun i ↦ germAt R hx (s i)) ≤
      (vanishing R (ZeroSet (R := R) s)).atPoint x := by
  rw [Ideal.span_le,Set.range_subset_iff]
  intro i
  exact (vanishing R (ZeroSet (R := R) s)).germ_mem hx
    ((vanishing_iff _).mpr fun y h ↦ (zeros_iff s y.property).mp h i)

theorem local_radical (hR : IsComplexSpace R) (s : Fin m → Sections R.space U)
    (hx : x ∈ U) (t : Sections R.space U) :
    germAt R hx t ∈ (Ideal.span (Set.range fun i ↦ germAt R hx (s i))).radical ↔
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, (∀ i, R.value (U := U) ⟨y,hy⟩ (s i) = 0) →
        R.value (U := U) ⟨y,hy⟩ t = 0 := by
  have he : germAt R hx t ∈ (Ideal.span (Set.range fun i ↦ germAt R hx (s i))).radical ↔
      germAt R hx t ∈ (vanishing R (ZeroSet (R := R) s)).atPoint x :=
    ⟨fun h ↦ vanishing_radical _ _ _ (Ideal.radical_mono (vanish_equations s hx) h),
      germ_radical hR s hx t⟩
  rw [he,vanishing_germ]
  exact eventually_congr (Eventually.of_forall fun _ ↦ forall_congr' fun hy ↦
    imp_congr_left (zeros_iff _ hy))

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
