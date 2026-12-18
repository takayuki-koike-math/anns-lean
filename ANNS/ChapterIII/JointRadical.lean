module

public import ANNS.ChapterIII.ModelNullstellensatz

/-! # ANNS III.2.37. Radical membership descends to the quotient by the first tuple -/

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

open IteratedQuotient LocalCoordinates

variable (g : Fin n → Sections R.space ⊤) (f : Fin m → Sections R.space ⊤)
    (s : Fin m → Sections (equations (R := R) g).object.space ⊤)
    (hf : ∀ i, (equations (R := R) g).restriction ⊤ (f i) = s i)

theorem project_germ (J : DefiningIdeal R) (p : J.base) (u : Sections R.space ⊤)
    (t : Sections J.object.space ⊤) (h : J.restriction ⊤ u = t) :
    J.germRestrict p (globalGerm R p.val u) = globalGerm J.object p t :=
  (J.germRestrict_apply p trivial u).trans (congrArg (globalGerm J.object p) h)

include hf in
theorem project_radical (p : (equations (R := R) g).base) (z : LocalRing R p.val)
    (hz : z ∈ (Ideal.span (Set.range fun k ↦ globalGerm R p.val (Fin.append g f k))).radical) :
    (equations g).germRestrict p z ∈
      (Ideal.span (Set.range fun i ↦ globalGerm (equations g).object p (s i))).radical := by
  refine map_power ((equations g).germRestrict p) ?_ hz
  intro k
  refine Fin.addCases ?_ ?_ k
  · intro i
    rw [Fin.append_left]
    have he : (equations g).germRestrict p (globalGerm R p.val (g i)) = 0 := by
      rw [← RingHom.mem_ker,DefiningIdeal.germRestrict_ker]
      exact (equations g).germ_mem trivial (DefiningIdeal.generated_member g i)
    rw [he]
    exact zero_mem _
  intro i
  rw [Fin.append_right]
  apply Ideal.subset_span
  exact ⟨i,(project_germ (equations g) p (f i) (s i) (hf i)).symm⟩

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
