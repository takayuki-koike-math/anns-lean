module

public import ANNS.ChapterIII.PointDivisorIdeal
public import ANNS.ChapterIII.DivisorPullOpen
public import ANNS.ChapterIII.WeilTotalTransform

/-! # ANNS III.2.70. Pullback of a global regular equation and its divisor. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open LocalEquation Fractions

theorem pull_global {a : Sections R.space ⊤} {b : Sections T.space ⊤}
    (ha : Regular R a) (hb : Regular T b)
    (e : read φ (U := ⊤) (Z := ⊤) (fun _ _ ↦ trivial) a = b) :
    IsPull φ (principal R ⊤ (liftUnit ha)) (principal T ⊤ (liftUnit hb)) := by
  subst b
  intro y
  exact carries_read ha (fun _ _ ↦ trivial) hb ⟨y,trivial⟩

theorem transform_global (h : IsComplexManifold R) (g : IsComplexManifold T)
    (u : Full φ) {a : Sections R.space ⊤} {b : Sections T.space ⊤}
    (ha : Regular R a) (hb : Regular T b)
    (e : read φ (U := ⊤) (Z := ⊤) (fun _ _ ↦ trivial) a = b) :
    transform h g u (Principal.divisor h (liftUnit ha)) = Principal.divisor g (liftUnit hb) := by
  change transform h g u (toWeil h (principal R ⊤ (liftUnit ha))) = _
  rw [transform_cartier,(isTotal _ _ u _).unique (pull_global ha hb e)]
  rfl

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
