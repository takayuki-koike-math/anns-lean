module

public import ANNS.ChapterIII.PlaneCurveLines
public import ANNS.ChapterIII.ExceptionalOpen

/-! # ANNS Exercise III.3. Irreducibility of a projective line by density of an affine axis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

theorem line_extend (h : i ≠ j) {D : Set R.space} (hc : IsClosed D)
    (hd : ∀ x ∈ line j,x ∈ windows i → x ∈ D) : line j ⊆ D := by
  intro x hx
  by_cases hi : x ∈ windows i
  · exact hd x hx hi
  induction x using Projectivization.ind with
  | h v hv =>
    have h0 := (line_mk i hv).mp ((line_iff i).mpr hi)
    have hj := (line_mk j hv).mp hx
    let w (t : ℂ) : H 3 := v + t • (Pi.single i 1 : H 3)
    have e : w 0 = v := by simp [w]
    have hw (t : ℂ) : w t i = t := by simp [w,h0]
    have hn (t : ℂ) : w t ≠ 0 := by
      intro ht
      have ez : t = 0 := (hw t).symm.trans (congrFun ht i)
      exact hv (e.symm.trans (ez ▸ ht))
    let u (t : ℂ) := Projectivization.mk ℂ (w t) (hn t)
    have hu : Continuous u :=
      Projectivization.continuous_mk (continuous_const.add (continuous_id.smul continuous_const)) hn
    have e0 : u 0 = Projectivization.mk ℂ v hv := by unfold u; congr 1
    rw [← e0]
    apply hc.mem_of_tendsto (hu.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply hd
    · unfold u
      rw [line_mk]
      simp [w,Pi.single_eq_of_ne h.symm,hj]
    exact (mem_chartDomain_mk _ _ _).mpr ((hw t).trans_ne ht)

theorem line_irreducible (i : Ind) (k : Fin 2) :
    Components.Irreducible R (line (i.succAbove k)) := by
  have hp := Exceptional.irreducible_image (panel i).incl (PlaneCusp.axis_irreducible k)
  have hs : (panel i).incl.val.base '' Node.axis k ⊆ line (i.succAbove k) :=
    image_subset_iff.mpr (preimage_line i k).ge
  have lift (D : Set R.space) (a : AnalyticSubset R D)
      (q : (panel i).incl.val.base '' Node.axis k ⊆ D) : line (i.succAbove k) ⊆ D := by
    apply line_extend (i:=i) (Fin.succAbove_ne i k).symm (analytic_closed a)
    intro x hx hi
    have e : (panel i).incl.val.base (ratios (pivot i) x) = x := point_ratios _ hi
    refine q ⟨_,?_,e⟩
    rw [← preimage_line i k,mem_preimage,e]
    exact hx
  refine ⟨hp.1.mono hs,fun B C b c t => ?_⟩
  exact (hp.2 B C b c (hs.trans t)).imp (lift B b) (lift C c)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
