module

public import ANNS.ChapterIII.ConeComparison
public import ANNS.ChapterIII.OpenCartierChange
public import ANNS.ChapterIII.ConeParity

/-! # ANNS III.2.68. Read multiplicities on the smooth locus as literal equality of Weil divisors. -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

namespace SmoothPart

variable (i : R ⟶ X) [LocallyRingedSpace.IsOpenImmersion i.val]

theorem equality_iff (hv : ∀ p : R.space, i.val.base p ≠ vertex)
    (h : IsComplexManifold R) {Ω : Opens X.space} (e : ∀ p : R.space, i.val.base p ∈ Ω)
    (d : Section X Ω) (m : ℤ) :
    toWeil h (onOpen i e d) = Weil.restrict i (example_2_31_i h) (m • D) ↔
      ∀ p : R.space, d.val ⟨_,e p⟩ = transverse (i.val.base p) ^ m := by
  rw [map_zsmul,← comparison i hv h,← toWeil_zpow,(toWeil_injective h).eq_iff]
  constructor
  · intro he p
    apply (onOpen_iff i e d p ((carries_transverse i hv p).zpow m)).mp
    rw [he,map_zpow]
  intro he
  apply Cartier.ext
  intro p
  rw [map_zpow]
  exact (onOpen_iff i e d p ((carries_transverse i hv p).zpow m)).mpr (he p)

attribute [local instance] OpenLift.incl_open

variable (Ω : Opens X.space)

def punctured : Opens X.space := by
  let := space.hausdorff
  exact ⟨(Ω : Set X.space) \ {vertex},Ω.isOpen.sdiff isClosed_singleton⟩

abbrev part := X.restrict (punctured Ω)
abbrev incl := LocRingSpC.inclusion X (punctured Ω)
theorem mem (p : (part Ω).space) : (incl Ω).val.base p ∈ Ω := p.property.1
theorem avoids (p : (part Ω).space) : (incl Ω).val.base p ≠ vertex := p.property.2

theorem manifold : IsComplexManifold (part Ω) := by
  let := space.hausdorff
  let := space.countable
  refine ⟨inferInstanceAs (T2Space (punctured Ω)),
    inferInstanceAs (SecondCountableTopology (punctured Ω)),fun p ↦ ⟨2,?_⟩⟩
  exact ModeledAt.of_open (incl Ω) (Sheet.smooth_off _ (avoids Ω p))

def fromCartier (d : Section X Ω) : Weil.Divisor (part Ω) :=
  toWeil (manifold Ω) (onOpen (incl Ω) (mem Ω) d)

def fromWeil : Weil.Divisor X →+ Weil.Divisor (part Ω) :=
  Weil.restrict (incl Ω) (example_2_31_i (manifold Ω))

theorem represents_iff (d : Section X Ω) (m : ℤ) :
    fromCartier Ω d = fromWeil Ω (m • D) ↔ Represents d m := by
  refine (equality_iff (incl Ω) (avoids Ω) (manifold Ω) (mem Ω) d m).trans ?_
  exact ⟨fun he p hp ↦ he ⟨p.val,p.property,hp⟩,fun he p ↦ he _ (avoids Ω p)⟩

end SmoothPart

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
