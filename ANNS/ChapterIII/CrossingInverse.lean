module

public import ANNS.ChapterIII.CrossingSlice
public import ANNS.ChapterIII.BiholomorphicGerm
public import ANNS.ChapterIII.ChartFromInverse

/-! # ANNS III.2.69. A transverse family of analytic equations in a Euclidean chart gives normal crossings. -/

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

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Atlas ChartModel

theorem of_inverse {S : Set (H n)} {z : H n} {f : H n → H n} {s : Finset (Fin n)}
    (hn : s.Nonempty) (hf : AnalyticAt ℂ f z) (hd : Function.Bijective (fderiv ℂ f z))
    (he : ∀ᶠ y in 𝓝 z, y ∈ S ↔ ∃ j ∈ s, f y j = f z j) :
    NormalAt (plain n).object S z := by
  obtain ⟨g,U,V,hz,hv,hu,_,hb⟩ := Biholomorphic.local_inverse hf hd he (univ_mem (α := H n))
  let a : Chart (H n) := ⟨n,hb.homeo⟩
  have ha : (plain n).Admits a := admits_of_inverse hb.homeo
    (fun _ hy ↦ plain_iff.mpr (hb.forward _ hy))
    (fun _ hy ↦ regular_plain.mpr (plain_iff.mpr (hb.backward _ hy)))
  let p : target a := ⟨f z,hv⟩
  refine ⟨⟨n,target a,morphism (param_regular ha),param_open ha,p,hb.left hz⟩,s,hn,?_⟩
  apply Eventually.of_forall
  intro q
  change g q.val ∈ S ↔ ∃ j ∈ s, q.val j = f z j
  have hw : g q.val ∈ S ↔ ∃ j ∈ s, f (g q.val) j = f z j := hu (hb.invMap q.property)
  rwa [hb.right q.property] at hw

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
