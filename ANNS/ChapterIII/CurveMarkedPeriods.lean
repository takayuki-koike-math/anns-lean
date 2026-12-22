module

public import ANNS.ChapterIII.PlaneCoverQuotients
public import ANNS.ChapterIII.CurveReferencePositivity

/-! # ANNS v1.2 pp.516–517, III.2.177–178. From a normalized period group to a Weierstrass period pair -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}


open TranslationCurve.PlaneCover

/-- The marking used in the proof of III.2.177. -/
def Marked (P : PeriodPair) : Prop := P.ω₁ = 1 ∧ 0 < P.ω₂.im

theorem independent {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1:ℂ),τ] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have he := congrArg Complex.im h
  have hb : b = 0 := by
    have e : b * τ.im = 0 := by simpa [Complex.real_smul] using he
    exact (mul_eq_zero.mp e).resolve_right hτ.ne'
  exact ⟨by simpa [hb,Complex.real_smul] using h,hb⟩

def periods (τ : ℂ) (hτ : 0 < τ.im) : PeriodPair := ⟨1,τ,independent hτ⟩

theorem lattice {L : Submodule ℤ ℂ} {τ : ℂ} (h : Normalized L τ) :
    (periods τ h.1).lattice = L := by
  ext z
  rw [PeriodPair.mem_lattice,h.2 z]
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i,j,by simpa [periods] using e.symm⟩
  rintro ⟨i,j,e⟩
  exact ⟨i,j,by simpa [periods] using e.symm⟩

theorem transport {L : Submodule ℤ ℂ} [DiscreteTopology L] (P : PeriodPair)
    (he : P.lattice = L) (u : (Elliptic.model L).Biholo A) :
    Nonempty (A.Biholo (torusAtlas P)) := by
  subst L
  exact ⟨u.symm⟩

theorem marked_model (h : MarkedElliptic A) :
    ∃ P : PeriodPair, Marked P ∧ Nonempty (A.Biholo (torusAtlas P)) := by
  obtain ⟨τ,L,hd,_,hn,⟨u⟩⟩ := h
  exact ⟨periods τ hn.1,⟨rfl,hn.1⟩,transport _ (lattice hn) u⟩

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
