import ANNS.ChapterIII.KazamaComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace Topology Function ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Kazama ANNS.ChapterIII.Kazama.Suspension
open ANNS.ChapterIII.Kazama.Suspension.BaseCurve
open scoped Classical ANNS.ChapterIII.SectionTopology
attribute [local instance] sheafModule curveScalar
variable {a u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

example {θ : ℝ} (ha : 1 < ‖a‖) (h : Irrational θ) :
    Statement (windows ha) θ := kazama_of_norm ha h
example {θ : ℝ} (h : Irrational θ) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (sheafH A (phase_norm θ) starPlane q) := (kazama A h).1 q hq
example (U : Opens ℂ) (s : B A (bothOpen A)) :
    pullDerived A hu U 1 (connect A s) = connecting A hu U (pullOverlap A hu U s) :=
  pullDerived_connect A hu U s
example (U : Opens ℂ) (x : curveH A 1) :
    pullDerived A hu U 1 x = onClasses A hu U x := pullDerived_one A hu U x
example (d : Bound u) (x : curveH A 1) :
    let _ := curveTopology A
    let _ := oneTopology A hu circular_star
    classesEquiv A hu d x = pullDerived A hu starPlane 1 x := pullDerived_iso A hu d x
example {θ : ℝ} (h : Irrational θ) (d : Bound (phase θ)) :
    let _ := curveTopology A
    let _ := oneTopology A (phase_norm θ) circular_star
    ∃ e : curveH A 1 ≃L[ℂ] sheafH A (phase_norm θ) starPlane 1,
      ∀ x, e x = pullDerived A (phase_norm θ) starPlane 1 x := ((kazama A h).2.1 d).1
example {θ : ℝ} (h : Irrational θ) (d : ¬ Bound (phase θ)) :
    let _ := oneTopology A (phase_norm θ) circular_star
    let L := sheafH A (phase_norm θ) starPlane 1
    ¬ T2Space L ∧ ¬ FiniteDimensional ℂ L := (kazama A h).2.2 d

end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace Topology Function
open ANNS.ChapterIII.Kazama ANNS.ChapterIII.Kazama.Suspension
open scoped Classical ANNS.ChapterIII.SectionTopology
attribute [local instance] sheafModule
variable {U : Opens ℂ} {a u : ℂ} (A : Windows a) (hu : ‖u‖ = 1) (c : Circular U)

example :
    zeroTopology A hu c = TopologicalSpace.induced
      (fun x => asFunction A hu (domain A hu U) (sectionsZero A hu U x)) inferInstance :=
  zero_induced A hu c
example :
    let _ := sectionTop A hu (domain A hu U)
    let _ := zeroTopology A hu c
    sheafH A hu U 0 ≃L[ℂ] O A hu (domain A hu U) := sectionsZeroTop A hu c
example :
    let _ := sectionTop A hu (intersection A hu U)
    let _ := oneTopology A hu c
    IsQuotientMap (connecting A hu U) := connecting_quotient A hu c
example :
    oneTopology A hu c = @TopologicalSpace.coinduced _ _
      (connecting A hu U) (sectionTop A hu (intersection A hu U)) :=
  one_coinduced A hu c
example (f g : O A hu (intersection A hu U)) :
    connecting A hu U f = connecting A hu U g ↔
      ∃ b : chartPair A hu U, boundary A hu U b = f - g := equal_classes A hu f g
example :
    let _ := sectionTop A hu (firstRegion A hu U)
    let _ := sectionTop A hu (secondRegion A hu U)
    let _ := sectionTop A hu (intersection A hu U)
    Continuous (boundary A hu U) := boundary_cont A hu c
example :
    let _ := oneTopology A hu c
    IsTopologicalAddGroup (sheafH A hu U 1) ∧ ContinuousSMul ℂ (sheafH A hu U 1) :=
  one_tvs A hu c
example (k : Nonresonant u) :
    let _ := oneTopology A hu circular_star
    T2Space (sheafH A hu starPlane 1) ↔ Bound u := hausdorff_one_iff A hu k

end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace Function ANNS.ChapterII
open ANNS.ChapterIII.Kazama ANNS.ChapterIII.Kazama.Suspension
open scoped Classical ANNS.ChapterIII.SectionTopology
attribute [local instance] sheafModule openModule
variable {a u : ℂ} (A : Windows a) (hu : ‖u‖ = 1) (d : Bound u)

example (b : Bool) :
    ANNS.ChapterIII.Kazama.Limit hu b ≃ₗ[ℂ] neighborhoodLimit A hu b := germEquiv A hu b
example : neighborhoodLimit A hu false ≃ₗ[ℂ] neighborhoodLimit A hu true :=
  punctureGermIso A hu d
example (b : Bool) : neighborhoodLimit A hu b ≃ₗ[ℂ] ℂ := germCoefficient A hu d b
example (W : NeighborhoodIndex (centre A hu)) (x : localGroup A hu false W) :
    punctureGermIso A hu d (germ A hu false W x) =
      germ A hu true W (cutOpen A hu (part_le A hu W) x) := punctureGermIso_of A hu d W x
example (x : neighborhoodLimit A hu false) :
    germCoefficient A hu d true (punctureGerms A hu x) = germCoefficient A hu d false x :=
  germCoefficient_restrict A hu d x
example (i : Radii) (x : sheafH A hu (disc false (size i)) 1) :
    punctureGerms A hu (discGerm A hu false i x) =
      discGerm A hu true i (restriction A hu (delete_zero (size i)) 1 x) :=
  puncture_discGerm A hu i x
example (b : Bool) (i : Radii) (f : Space (disc b (size i))) :
    germCoefficient A hu d b
      (discGerm A hu b i (representOne A hu (circular_disc b (size i))
        (0,embed A.l A.h f))) = coefficient f :=
  coefficient_seam A hu b i d f
example (b : Bool) (i : Radii) (g : E1 A (disc b (size i))) :
    germCoefficient A hu d b
      (discGerm A hu b i (representOne A hu (circular_disc b (size i)) g)) =
      coefficient (differenceMean A g) := coefficient_rep A hu b i d g

end

noncomputable section
open ANNS ANNS.ChapterIII.Kazama Filter
open scoped Real
variable {θ : ℝ}

example (n : ℕ) : 4 * intDist (n*θ) ≤ delta (phase θ) n ∧
    delta (phase θ) n ≤ 2 * π * intDist (n*θ) := delta_bounds θ n
example : Bound (phase θ) ↔ AsymptoticallyPositive θ := bound_phase_iff θ
example (h : ChapterI.Diophantine θ) : Bound (phase θ) := bound_of_diophantine h
example (h : AsymptoticallyPositive θ) : Irrational θ := positive_irrational h
example : ¬ ChapterI.Diophantine (liouvilleNumber 10) ∧ Bound (phase (liouvilleNumber 10)) :=
  ⟨Factorial.non_diophantine,(bound_phase_iff _).mpr Factorial.positive⟩
example : ∀ᶠ x in residual ℝ, Irrational x ∧ ¬ Bound (phase x) := residual_zero
example : Dense {x | Irrational x ∧ ¬ Bound (phase x)} := dense_zero

end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace Topology Function ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Kazama ANNS.ChapterIII.Kazama.Suspension
open ANNS.ChapterIII.Kazama.Suspension.BaseCurve
open scoped Classical ANNS.ChapterIII.SectionTopology
attribute [local instance] sheafModule curveScalar
variable {a u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

example (k : Nonresonant u) (d : ¬ Bound u) :
    ∃ f : Space starPlane, ∀ b : Space starPlane, ¬ Euler.Solves (circular_star hu) f b :=
  Euler.unsolvable (circular_star hu) hu k d
example (k : Nonresonant u) (d : ¬ Bound u) :
    ∃ f : Space starPlane,
      connecting A hu starPlane (seamOperator A hu (Euler.weighted f)) ≠ 0 :=
  seam_outside A hu k d
example (f : Space starPlane) :
    connecting A hu starPlane (seamOperator A hu f) = 0 ↔
      f ∈ (operator (circular_star hu)).range := seam_zero_iff A hu f
example (d : Bound u) (s : O A hu (intersection A hu starPlane)) :
    ∃ (t : chartPair A hu starPlane) (b : ℂ),
      s = boundary A hu starPlane t + seamOperator A hu (constants b) := reduce_to_seam A hu d s
example (b : ℂ) (v : Total A hu) (hv : v ∈ intersection A hu starPlane) :
    let s := ANNS.ChapterIII.ComplexGeometry.Atlas.extend
      (asRing A hu (seamOperator A hu (constants b)))
    ∀ᶠ y in 𝓝 v, s y = s v := seam_constant_near A hu b v hv

end
