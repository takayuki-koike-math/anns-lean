module

public import ANNS.ChapterIII.RegularSheetRealization
public import ANNS.ChapterIII.StalkSurjections
public import ANNS.ChapterIII.IntrinsicFunctions

/-! # ANNS III.2.100. The projection from the resolution surjects on stalks at all regular points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (y : s.domain.space) {u : H n → WithBot ℝ}

variable {s h a b C K q y} {T₀ : StrongDual ℂ (Test h a C K (p*2))}

open Cartier.Puncture Cartier.Pullback

theorem sharp_regular {z : s.domain.space} (hz : z ∈ s.good) :
    Function.Surjective (sharp s.arrow z) := by
  have := s.modification.open_comp
  let i := incl s.map s.modification.analytic
  let x : s.good := ⟨z,hz⟩
  have hi : Function.Surjective (sharp s.map z) :=
    left_surj (f := i) (g := s.map) x (openStalk i x).injective
      (openStalk (i ≫ s.map) x).surjective
  exact comp_surj z hi ((vanishing R A).germRestrict_surjective (s.map.val.base z))

theorem lift_function {z : s.domain.space} (hz : z ∈ s.good)
    {O : Opens s.domain.space} (ho : z ∈ O) {g : s.domain.space → ℂ}
    (hg : ∀ w ∈ O,s.smooth.chart.atlas.Good g w) (h : IsComplexManifold R) :
    ∃ f : R.space → ℂ,h.chart.atlas.Good f (s.project z) ∧
      g =ᶠ[𝓝 z] f ∘ s.project := by
  obtain ⟨u,hu⟩ := (Reconstruction.represents_iff s.smooth.chart.patches).mpr hg
  obtain ⟨v,hv⟩ := sharp_regular hz (germAt s.domain ho u)
  obtain ⟨L,hl,w,rfl⟩ := R.space.presheaf.exists_germ_eq v
  rw [sharp_germ] at hv
  obtain ⟨N,hn,i,j,he⟩ := s.domain.space.presheaf.germ_eq z _ ho _ _ hv
  let f (t : R.space) := if ht : t ∈ L then R.value (U := L) ⟨t,ht⟩ w else 0
  have hf' (x : L) : f x.val = R.value x w := dite_eq_left x.property
  have hf : Represents (X := R) L f := ⟨w,fun x ↦ (hf' x).symm⟩
  refine ⟨f,(Reconstruction.represents_iff h.chart.patches).mp hf _ hl,?_⟩
  filter_upwards [N.isOpen.mem_nhds hn] with t ht
  have he' := congrArg (s.domain.value (U := N) ⟨t,ht⟩) he
  exact (hu ⟨t,j.le ht⟩).symm.trans ((value_res j.le u ⟨t,ht⟩).symm.trans
    (he'.symm.trans ((value_res i.le _ ⟨t,ht⟩).trans
    ((remark_3_95 s.arrow (V := L) ⟨t,i.le ht⟩ w).trans (hf' ⟨_,i.le ht⟩).symm))))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
