module

public import ANNS.ChapterIII.LevelSheet
public import ANNS.ChapterIII.SliceGenerators
public import ANNS.ChapterIII.IdealGenerators

/-! # ANNS III.2.52. Division along the regular level gives its full vanishing ideal -/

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

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

open Slice Atlas

namespace Level

variable {f : H n → H r} (a : Level p f d)

theorem equations (y : D) (hy : y ∈ a.frame.domain) :
    (AnalyticGeometry.vanishing (model D) (zeros D f)).atPoint y =
      generatedAt (R := model D) a.frame.equation hy := by
  rw [atlas_vanishing]
  exact ((domain D).vanishing (zeros D f)).atPoint_span a.frame.generator a.frame.spans hy

include a in
theorem finite : (AnalyticGeometry.vanishing (model D) (zeros D f)).FiniteAt p :=
  ⟨a.frame.domain,a.frame.mem,r,a.frame.equation,a.equations⟩

theorem equation_germ (j : Fin r) (hj : AnalyticAt ℂ (fun z ↦ f z j) p.val) :
    center p (germAt (model D) (U := a.frame.domain) (x := p) a.frame.mem (a.frame.equation j)) =
      Oka.germAt (fun z ↦ f z j) p.val hj := by
  rw [Euclidean.atPoint]
  apply Oka.germAt_congr
  change ∀ᶠ z in 𝓝 p.val, Euclidean.extend a.frame.domain (a.frame.equation j) z = f z j
  rw [Euclidean.eventually_ambient p]
  filter_upwards [a.frame.domain.isOpen.eventually_mem (show p ∈ a.frame.domain from a.frame.mem)]
    with y hy
  rw [Euclidean.value hy]
  exact (Atlas.value (a.frame.equation j) ⟨y,hy⟩).trans (congrFun (a.eq y.val) j)

include a in
theorem le (I : Ideal (LocalRing (model D) p)) (hf : AnalyticAt ℂ f p.val)
    (hm : ∀ i (hi : AnalyticAt ℂ (fun z ↦ f z i) p.val),
      Oka.germAt (fun z ↦ f z i) p.val hi ∈ Ideal.map (center p).toRingHom I) :
    (AnalyticGeometry.vanishing (model D) (zeros D f)).atPoint p ≤ I := by
  rw [a.equations p a.frame.mem,generatedAt,Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  have hj := (analyticAt_pi_iff (f := fun i w ↦ f w i)).mp hf j
  rw [← I.comap_map_of_bijective (center p).toRingHom (center p).bijective]
  exact Ideal.mem_comap.mpr ((a.equation_germ j hj).symm ▸ hm j hj)

end Level

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
