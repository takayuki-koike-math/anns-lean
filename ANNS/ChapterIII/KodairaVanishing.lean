module

public import ANNS.ChapterIII.KodairaStrata
public import ANNS.ChapterIII.VanishingAssemblies

/-! # ANNS III.2.119. Kodaira vanishing in all positive degrees, allowing different dimensions on different components -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Kodaira

open Atlas HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.ChapterII.Ringed
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000


attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

variable {A : Atlas X} (L : Object A 1)

def summand (n : ℕ) : Modules.Mod A.object.space.toRingedSpace :=
  (Modules.direct (morphism (Lift.projection A (localMap A n))).val.toShHom).obj
    (twist L n).sheaf

variable [CompactSpace X]

/-- On the clopen decomposition by dimension the canonical twist is the finite sum
of the direct images of the sheaves of holomorphic ΛⁿT*X ⊗ L sections. -/
def canonicalSheaf : Modules.Mod A.object.space.toRingedSpace := by
  letI := (finite_range A).fintype
  exact ⨁ (fun i : range A.dim ↦ summand L i.val)

variable [T2Space X] (h : L.data.Metric)

/-- ANNS v1.2, III.2.119, p.471. No purity, connectedness or nonemptiness assumption. -/
theorem theorem_2_119 (hp : h.IsPositive) : Cartan.PositiveVanishing (canonicalSheaf L) := by
  let := (finite_range A).fintype
  refine vanishing_sum (fun i : range A.dim ↦ summand L i.val) ?_
  intro i
  exact vanishing_direct (Lift.projection A (localMap A i.val))
    (piece_closed A i.val).isClosedEmbedding_subtypeVal _ (vanishing_piece L i.val h hp)

theorem canonical_vanishes (hp : h.IsPositive) (q : ℕ) (hq : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of X) _ ⊤ q).obj (canonicalSheaf L)) :=
  theorem_2_119 L h hp q hq

end Kodaira

end ANNS.ChapterIII.ComplexGeometry
