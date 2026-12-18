module

public import ANNS.ChapterIII.OpenGermDimension
public import ANNS.ChapterIII.ClosedAnalyticImage

/-! # ANNS III.2.44. Local equations for a germ under a closed embedding -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

open IdealComparison QuotientCoherence

variable (K : DefiningIdeal R) {p : K.base} {E F : Set K.base}

theorem closed_analytic (hJ : LocallyFinitelyGenerated K.asModule)
    (ha : Analytic K.object p (setGerm K.object p E)) :
    Analytic R p.val (setGerm R p.val (K.j '' E)) := by
  apply equations_iff.mpr
  obtain ⟨D,hy,m,s,hs⟩ := equations_iff.mp ha
  obtain ⟨U,rfl⟩ := K.pre_surjective D
  obtain ⟨V,v,hv,n,f,g,hf,hg⟩ := local_presentation K hJ s (x := p.val) hy
  have i : K.pre V ≤ K.pre U := fun _ h ↦ v h
  have e (q : K.base) (hq : q.val ∈ V) (a : Fin m) :
      R.value (U := V) ⟨q.val,hq⟩ (f a) =
        K.object.value (U := K.pre U) ⟨q,v hq⟩ (s a) := by
    rw [← K.value_restrict (U := V) ⟨q,hq⟩,hf]
    exact value_res (R := K.object) i (s a) ⟨q,hq⟩
  refine ⟨V,hv,n+m,Fin.append g f,?_⟩
  rintro ⟨q,hq⟩
  constructor
  · rintro ⟨z,hz,rfl⟩ a
    refine Fin.addCases ?_ ?_ a
    · intro b
      rw [Fin.append_left]
      exact (support_span K g hg ⟨z.val,hq⟩).mp z.property b
    intro b
    rw [Fin.append_right]
    exact (e z hq b).trans ((hs ⟨z,v hq⟩).mp hz b)
  intro h
  have hq' := (support_span K g hg ⟨q,hq⟩).mpr fun a ↦ by
    simpa only [Fin.append_left] using h (Fin.castAdd m a)
  refine ⟨⟨q,hq'⟩,(hs ⟨⟨q,hq'⟩,v hq⟩).mpr fun a ↦ ?_,rfl⟩
  refine (e ⟨q,hq'⟩ hq a).symm.trans ?_
  simpa only [Fin.append_right] using h (Fin.natAdd n a)

theorem closed_le :
    setGerm R p.val (K.j '' E) ≤ setGerm R p.val (K.j '' F) ↔
    setGerm K.object p E ≤ setGerm K.object p F := by
  rw [set_le,set_le]
  have hf : Topology.IsEmbedding K.j := K.inclusion_closed.isEmbedding
  constructor
  · intro h
    filter_upwards [hf.continuous.continuousAt.eventually h] with z hz he
    obtain ⟨w,hw,eq⟩ := hz ⟨z,he,rfl⟩
    exact hf.injective eq ▸ hw
  intro h
  rw [hf.isInducing.nhds_eq_comap] at h
  filter_upwards [eventually_comap.mp h] with y hy
  rintro ⟨z,hz,rfl⟩
  exact ⟨z,hy z rfl hz,rfl⟩

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
