module

public import ANNS.ChapterIII.SeriesComparison
public import ANNS.ChapterIII.RegularSheetTrace
public import ANNS.ChapterIII.RegularSheetPull
public import ANNS.ChapterIII.RestrictionOnSheet

/-! # ANNS III.2.100. The regular-sheet formula with the Chapter I complex orientation and normalization. -/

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

namespace Direct

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Series p n}
    {T : Field (Current D) n}

variable {s : RegularIntegration.Param R A} {b : s.smooth.chart.atlas.Pure p}
    {y : s.domain.space}

theorem IsWedge.on_sheet (hs : IsWedge h a C K q T₀ V Ω u S)
    (ha₀ : AnalyticSubset R A) (hd : ∀ z,localDim (subspace R A) z = p)
    (ht : T₀ = s.current h a b C K ha₀ hd)
    (hh : s.SheetChart h a b q y U) (W : Window h a q Ω U)
    (hu : Psh U u) (hp : Potential (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q))
    (η : Field (Bidegree.Test Ω) n) :
    action Ω S η = (2:ℂ)^p * action (s.parameterDomain h a b q y U)
      (PotentialCurrent.current (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q))
      (hh.proper.pullTest (Restriction.push (W.inner.trans W.outer) η)) := by
  let Q := hh.proper.family W.compact W.outer
  have ha := hh.proper.admissible W.compact W.outer hp
  have hg : IsWedge h a C K q T₀ U Ω u (Q.wedge Ω ha) :=
    ⟨_,⟨_,hh.realizes ha₀ hd ht W,Q.series_admissible ha,(Q.series_weighted Ω (Q.mass ha)).symm⟩,rfl⟩
  rw [hs.unique_on hg (hu.mono (W.inner.trans W.outer))]
  exact hh.proper.compact_wedge W.compact W.outer W.inner hp η

theorem IsWedge.usual (hs : IsWedge h a C K q T₀ V Ω u S)
    (ha₀ : AnalyticSubset R A) (hd : ∀ z,localDim (subspace R A) z = p)
    (ht : T₀ = s.current h a b C K ha₀ hd)
    (hh : s.SheetChart h a b q y U) (W : Window h a q Ω U)
    (hu : Potential U u) (hp : Potential (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q)) :
    ∃! T : Field (Current (s.parameterDomain h a b q y U)) p,
      PotentialCurrent.Pull (s.viewC h a b y q) (PotentialCurrent.current U u) T ∧
      ∀ η,action Ω S η = (2:ℂ)^p * action (s.parameterDomain h a b q y U) T
        (hh.proper.pullTest (Restriction.push (W.inner.trans W.outer) η)) := by
  have hf := s.parameter_sub h a b q y (U := U)
  have hT : PotentialCurrent.Pull (s.viewC h a b y q) (PotentialCurrent.current U u)
      (PotentialCurrent.current (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q)) :=
    ⟨hf.analytic,hf.map,u,⟨hu,rfl⟩,hp,rfl⟩
  exact ⟨_,⟨hT,hs.on_sheet ha₀ hd ht hh W hu.psh hp⟩,fun _ he => he.1.unique hT⟩

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
