module

public import ANNS.ChapterIII.PureClassComparison
public import ANNS.ChapterIII.FlatDeRhamHarmonic

/-! # ANNS III.2.126. The class map for a single type does not depend on the Kähler metric -/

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

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

variable [T2Space X] [CompactSpace X]
open Dolbeault

def representative (p q : ℕ) (c : Dol P p q) : DCycles P p q :=
  let v := (harmonicIso g u.metric p q).symm c
  ⟨v.val,Hodge.harmonic_closed g u.metric p q v⟩

theorem represent (c : Dol P p q) :
    dolClass P p q (representative g u p q c) = c :=
  (harmonicIso g u.metric p q).apply_symm_apply c

theorem representative_closed (hg : g.Kahler) (c : Dol P p q) :
    u.metric.connection.D ⊤ (P.asMixed ⊤ p q (representative g u p q c).val) = 0 :=
  (killed_by_all g u hg ((Partners.kernel_iff g u.metric _).mp
    ((harmonicIso g u.metric p q).symm c).property)).2.2.2.2.1

def pureCycle {v : P.Form ⊤ p q}
    (h : u.metric.connection.D ⊤ (P.asMixed ⊤ p q v) = 0)
    (e : p+q=k) : cycles u k :=
  ⟨P.asMixed ⊤ p q v, total_of_type (v := P.asMixed ⊤ p q v) v.property.2 e,h⟩

def pureMap (hg : g.Kahler) (hk : p+q = k) : Dol P p q →ₗ[ℂ] Group u k where
  toFun c := toClass u k (pureCycle u (representative_closed g u hg c) hk)
  map_add' v w := by
    rw [← map_add]
    apply congrArg
    apply Subtype.ext
    exact congrArg (P.asMixed ⊤ p q)
      (congrArg Subtype.val (map_add (harmonicIso g u.metric p q).symm v w)) |>.trans
        (map_add (P.asMixed ⊤ p q) _ _)
  map_smul' z v := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg
    apply Subtype.ext
    exact congrArg (P.asMixed ⊤ p q)
      (congrArg Subtype.val (map_smul (harmonicIso g u.metric p q).symm z v)) |>.trans
        (map_smul (P.asMixed ⊤ p q) _ _)

theorem pureMap_value (hg : g.Kahler) (hk : p+q=k) (y : DCycles P p q)
    (hy : u.metric.connection.D ⊤ (P.asMixed ⊤ p q y.val) = 0) :
    pureMap g u hg hk (dolClass P p q y) = toClass u k (pureCycle u hy hk) := by
  apply (toClass_eq u (pureCycle u (representative_closed g u hg (dolClass P p q y)) hk)
    (pureCycle u hy hk)).mpr
  exact pure_difference g u hg (represent g u _) (representative_closed g u hg _) hy hk

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
