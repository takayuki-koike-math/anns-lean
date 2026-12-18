module

public import ANNS.ChapterIII.DivisorOpenTest
public import ANNS.ChapterIII.DivisorSubmodule
public import ANNS.ChapterIII.MeromorphicIdentity

/-! # ANNS III.2.65. The section formula for connected opens and for every connected component -/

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

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open Principal

theorem units_iff (h : IsComplexManifold R) (L : Weil.Divisor R) (f : (M R U)ˣ) :
    f.val ∈ sections (ofWeil h L) U ↔ Weil.Effective (divisorOn h f + restrictTo h U L) := by
  change Allows _ _ ↔ _
  simpa only [toWeil_ofWeil] using inequality h (ofWeil h L) f

theorem connected (h : IsComplexManifold R) (L : Weil.Divisor R) [PreconnectedSpace U]
    (s : M R U) :
    s ∈ sections (ofWeil h L) U ↔
      s = 0 ∨ ∃ f : (M R U)ˣ, f.val = s ∧ Weil.Effective (divisorOn h f + restrictTo h U L) := by
  constructor
  · intro hs
    rcases zero_or_unit h s with h0|hu
    · exact Or.inl h0
    exact Or.inr ⟨hu.unit,rfl,(units_iff h L hu.unit).mp hs⟩
  rintro (rfl|⟨f,rfl,hf⟩)
  · exact Submodule.zero_mem _
  exact (units_iff h L f).mpr hf

theorem component_open (h : IsComplexManifold R) (p : U) : IsOpen (connectedComponent p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  rw [connectedComponent_eq hq]
  exact component_mem (example_2_3_open h U) q

def piece (h : IsComplexManifold R) (p : U) : Opens R.space :=
  ⟨Subtype.val '' connectedComponent p,
    U.isOpen.isOpenMap_subtypeVal _ (component_open h p)⟩

theorem piece_le (h : IsComplexManifold R) (p : U) : piece h p ≤ U :=
  fun _ ⟨q,_,eq⟩ ↦ eq ▸ q.property

theorem piece_connected (h : IsComplexManifold R) (p : U) : ConnectedSpace (piece h p) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn)

theorem componentwise (h : IsComplexManifold R) (L : Weil.Divisor R) (s : M R U) :
    s ∈ sections (ofWeil h L) U ↔ ∀ p : U,
      res (piece_le h p) s = 0 ∨
        ∃ f : (M R (piece h p))ˣ, f.val = res (piece_le h p) s ∧
          Weil.Effective (divisorOn h f + restrictTo h (piece h p) L) := by
  constructor
  · intro hs p
    let := piece_connected h p
    exact (connected h L _).mp (allows_res hs (piece_le h p))
  intro hp p
  let := piece_connected h p
  have he : Allows (ofWeil h L) (res (piece_le h p) s) := (connected h L _).mpr (hp p)
  exact he ⟨p.val,p,mem_connectedComponent,rfl⟩

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
