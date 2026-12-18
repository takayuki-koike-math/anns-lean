module

public import ANNS.ChapterIII.CartierLocal
public import ANNS.ChapterIII.LocalCancellation
public import ANNS.ChapterIII.IsolatedZero

/-! # ANNS III.2.68. A regular or reduced meromorphic equation cannot acquire an isolated pole in dimension at least two -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Puncture

open Dimension
open scoped ENat

theorem unit (h : IsComplexSpace R) (hd : 1 < localDim R x) (hx : x ∈ U)
    (a : Sections R.space U) (ha : ∀ p : U, p.val ≠ x → IsUnit (germAt R p.property a)) :
    IsUnit (germAt R hx a) := by
  by_contra he
  have hi : Isolated R x (U := U) (fun _ : Fin 1 ↦ a) := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    rw [zeros_iff (R := R) _ hy,Set.mem_singleton_iff]
    constructor
    · intro hz
      by_contra hn
      exact (R.germValue_eq_zero y (germAt R hy a)).mp (hz 0) (ha ⟨y,hy⟩ hn)
    · rintro rfl _
      exact (R.germValue_eq_zero _ _).mpr he
  have hl := isolated_bound h _ hx hi
  exact hd.not_ge (by simpa only [Nat.cast_one] using hl)

theorem extends_meromorphic (h : IsComplexManifold R) (hd : 1 < localDim R x) (hx : x ∈ U)
    (f : (M R U)ˣ)
    (hf : ∀ p : U, p.val ≠ x → (atUnit R p f).val ∈ Set.range (embed _)) :
    (atUnit R ⟨x,hx⟩ f).val ∈ Set.range (embed _) := by
  obtain ⟨V,hv,i,s,t,he⟩ := local_reduced h f ⟨x,hx⟩
  apply (he ⟨x,hv⟩).hol_iff_unit.mpr
  apply unit (example_2_31_i h) hd hv t
  exact fun p hp ↦ (he p).hol_iff_unit.mp (hf ⟨_,i p.property⟩ hp)

end Puncture

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
