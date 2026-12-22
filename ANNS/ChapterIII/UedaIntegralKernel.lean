module

public import ANNS.ChapterIII.UedaEdgeClass
public import ANNS.ChapterII.TransitionExact

/-! # ANNS III.2.204. The kernel of real exponentiation in sheaf cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}

open CategoryTheory.Abelian

abbrev integral : ℤ →+ ℝ := Int.castAddHom ℝ

theorem turn_integral (k : ℤ) : turn (integral k) = 0 := by
  apply point_injective
  have h := Kazama.phase_shift (k:ℝ) k
  rw [sub_self] at h
  exact h.symm.trans (show Kazama.phase 0 = 1 by simp [Kazama.phase])

theorem integral_of_turn {t : ℝ} (e : turn t = 0) : (↑(round t) : ℝ) = t := by
  have h := (Kazama.delta_bounds t 1).1
  rw [Nat.cast_one,one_mul,Kazama.intDist_eq,Kazama.delta,pow_one,← point_turn,e] at h
  change 4 * |t - ↑(round t)| ≤ ‖(1:ℂ) - 1‖ at h
  rw [sub_self,norm_zero] at h
  exact (sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (t - ↑(round t))] :
    |t - ↑(round t)| = 0))).symm

def turnSequence (X : TopCat.{0}) : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (change X integral) (change X turn) (by
    ext U a
    apply Subtype.ext
    funext p
    exact turn_integral (a.val p))

theorem turn_exact (X : TopCat.{0}) : (turnSequence X).ShortExact := by
  have h := Transition.exact_of_sections (turnSequence X) (by
    intro U x y h
    apply Subtype.ext
    funext p
    have e := congrArg (fun v : (locallyConstant X ℝ).group U.unop => v.val p) h
    exact Int.cast_injective (α := ℝ) e) (by
    intro U y hy
    refine ⟨⟨round ∘ y.val,IsLocallyConstant.comp y.property round⟩,?_⟩
    apply Subtype.ext
    funext p
    exact integral_of_turn (congrArg (fun v : (locallyConstant X Torus).group U.unop => v.val p) hy))
  refine ShortComplex.ShortExact.mk' h.1 h.2 ?_
  constructor
  intro F a b he
  ext U y
  let x : (locallyConstant X ℝ).group U.unop :=
    ⟨angle ∘ y.val,IsLocallyConstant.comp y.property angle⟩
  have hx : (turnSequence X).g.hom.app U x = y := by
    apply Subtype.ext
    funext p
    exact turn_angle (y.val p)
  rw [← hx]
  exact ConcreteCategory.congr_hom
    (congrArg (fun f : (turnSequence X).X₂ ⟶ F => f.hom.app U) he) x

theorem kernel (x : Class X ℝ) :
    onClass X turn x = 0 ↔ ∃ k : Class X ℤ, onClass X integral k = x :=
  ((ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₂' _ (turn_exact X) 1)) x

theorem same_image (x y : Class X ℝ) :
    onClass X turn y = onClass X turn x ↔
      ∃ k : Class X ℤ, y = x + onClass X integral k := by
  rw [← sub_eq_zero,← map_sub,kernel]
  exact exists_congr fun _ => by rw [eq_sub_iff_add_eq,add_comm,eq_comm]

end ANNS.ChapterIII.UedaEstimate.Cech
