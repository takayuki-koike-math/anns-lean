module

public import ANNS.ChapterIII.VaryingClasses

/-! # ANNS III.2.12–13. A morphism on every simultaneous rank stratum -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

namespace Varying

open Locus FunctionRegularity.OpenRestriction

variable {M N : Modules.Mod (space A.functions)} (h : Modules.FiniteLocallyFree M)
    (k : Modules.FiniteLocallyFree N)

def source (p : ℕ × ℕ) : Object (A.openAtlas (common h k p)) p.1 :=
  Gluing.ofModule ((const_iff h (common h k p) p.1).mpr inf_le_left)

def target (p : ℕ × ℕ) : Object (A.openAtlas (common h k p)) p.2 :=
  Gluing.ofModule ((const_iff k (common h k p) p.2).mpr inf_le_right)

def compare (p : ℕ × ℕ) :
    ((onOpen A (common h k p)).obj M ⟶ (onOpen A (common h k p)).obj N) ≃
      ((source h k p).sheaf ⟶ (target h k p).sheaf) :=
  CategoryTheory.Iso.homCongr
    (Gluing.sectionIso ((const_iff h (common h k p) p.1).mpr inf_le_left))
    (Gluing.sectionIso ((const_iff k (common h k p) p.2).mpr inf_le_right))

abbrev Maps (p : ℕ × ℕ) :=
  {f : ∀ x, (source h k p).V x →ₗ[ℂ] (target h k p).V x //
    (source h k p).data.IsMap (target h k p).data f}

def varyingHom : (M ⟶ N) ≃ ∀ p, Maps h k p :=
  (Locus.morphisms (B := A.functions) h k
    (C := fun p ↦ (A.openAtlas (common h k p)).functions)
    (fun p ↦ compatible A (common h k p))).trans
      (Equiv.piCongrRight fun p ↦ (compare h k p).trans
        ((source h k p).data.homEquiv (target h k p).data))

theorem varyingHom_apply (a : M ⟶ N) (p : ℕ × ℕ) :
    varyingHom h k a p = ((source h k p).data.homEquiv (target h k p).data)
      (compare h k p ((onOpen A (common h k p)).map a)) := rfl

end Varying

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
