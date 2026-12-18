module

public import ANNS.ChapterIII.JointRadical
public import ANNS.ChapterIII.JointZeros

/-! # ANNS III.2.37. Passing from simultaneous ambient zeros to arbitrary nonreduced model germs -/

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

open LocalCoordinates IteratedQuotient

variable (D : Opens (H n)) (g : Fin k → Sections (model D).space ⊤)
    (f : Fin m → Sections (model D).space ⊤) (t : Sections (model D).space ⊤)
    (s : Fin m → Sections (equations (R := model D) g).object.space ⊤)
    (u : Sections (equations (R := model D) g).object.space ⊤)

theorem quotient_radical
    (hf : ∀ i, (equations (R := model D) g).restriction ⊤ (f i) = s i)
    (ht : (equations (R := model D) g).restriction ⊤ t = u)
    (p : (equations (R := model D) g).base)
    (h : ∀ᶠ y in 𝓝 p, y ∈ ZeroSet (R := (equations g).object) s →
      atPointValue (equations g).object y u = 0) :
    globalGerm (equations g).object p u ∈
      (Ideal.span (Set.range fun i ↦ globalGerm (equations g).object p (s i))).radical := by
  let J := equations (R := model D) g
  rw [← project_germ J p t u ht]
  apply project_radical g f s hf p
  apply model_radical D (Fin.append g f) t (show D from p.val)
  rw [J.inclusion_closed.isInducing.nhds_eq_comap] at h
  filter_upwards [eventually_comap.mp h] with y hy hz
  have e := (in_zeros (R := model D) (Fin.append g f) y).mpr hz
  rw [joint_zeros g f s hf] at e
  obtain ⟨w,hw,rfl⟩ := e
  refine (J.value_restrict (U := ⊤) ⟨w,trivial⟩ t).symm.trans ?_
  exact (congrArg (atPointValue J.object w) ht).trans (hy w rfl hw)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
