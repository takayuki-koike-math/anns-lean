module

public import ANNS.ChapterII.SingularEdgeGlobal
public import ANNS.ChapterII.ConvexGoodComparison

/-! # ANNS II.3.81. Independence of a triangulation in every degree for arbitrary abelian groups. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}


theorem cofinal_injective (h : GoodRefinements X) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Function.Injective (comparison X G m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  obtain ⟨κ,V,hv,hg,⟨r⟩⟩ := h D
  rw [← leg_apply _ _ _ hv r] at hx ⊢
  rw [comparison_good hv hg] at hx
  have e := (map_eq_zero_iff _ (proposition_3_81_good hv hg G m).injective).mp hx
  rw [e,map_zero]

theorem leray_agreement [T2Space X] [ParacompactSpace X] (h : Good U)
    (hl : Leray (GX X G) U) (m : ℕ) (x : Global (GX X G) m) :
    globalToSingular h hl m x = comparison X G m x := by
  obtain ⟨a,ha⟩ := (leray_bijective hl m).2 (globalMap (GX X G) m x)
  have e : leg (GX X G).obj m hl.1 a = x :=
    (global_bijective (GX X G) m).1 ((global_apply (GX X G) m hl.1 a).trans ha)
  rw [← e,globalToSingular_leg,comparison_good hl.1 h]

open SimplicialStars

variable (T : Triangulation X κ)

theorem triangulated (G : Type u) [AddCommGroup G] (m : ℕ) (x : Global (GX X G) m) :
    proposition_3_81 T G m x = comparison X G m x := by
  let : MetrizableSpace X := ANNS.LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact leray_agreement (stars_good T) (stars_leray T G) m x

theorem independent (S : Triangulation X τ) (G : Type u) [AddCommGroup G] (m : ℕ) :
    proposition_3_81 T G m = proposition_3_81 S G m := by
  apply AddEquiv.ext
  intro x
  rw [triangulated T,triangulated S]

theorem sheaf_independent (S : Triangulation X τ) (G : Type u) [AddCommGroup G]
    (m : ℕ) : proposition_3_81_sheaf T G m = proposition_3_81_sheaf S G m := by
  apply AddEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (proposition_3_81_cech T G m).surjective y
  exact DFunLike.congr_fun (independent T S G m) x

theorem arbitrary_cover (G : Type u) [AddCommGroup G] (m : ℕ)
    (hu : iSup U = ⊤) (x : Hc (GX X G) U m) :
    proposition_3_81 T G m (leg (GX X G).obj m hu x) = toSingular hu G m x := by
  rw [triangulated,comparison_leg]

theorem any_good_cover (G : Type u) [AddCommGroup G] (m : ℕ)
    (hu : iSup U = ⊤) (h : Good U) (x : Hc (GX X G) U m) :
    proposition_3_81 T G m (leg (GX X G).obj m hu x) = proposition_3_81_good hu h G m x := by
  rw [arbitrary_cover,toSingular_good hu h]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
