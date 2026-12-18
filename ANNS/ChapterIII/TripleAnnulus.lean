module

public import ANNS.ChapterIII.TripleRays
public import ANNS.ChapterIII.TripleMinorants
public import ANNS.ChapterIII.StrictGermPerturb

/-! # ANNS III.2.92. Perturbations on a neighborhood of the unit sphere with a single two-sided interval. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

def potential (t : ℝ) := barrier + t • traceFn

theorem potential_apply (t : ℝ) (z : H 2) :
    potential t z = barrier z + t * traceFn z := rfl

theorem perturb (hx : x ≠ 0) :
    ∃ V : Set (H 2), IsOpen V ∧ x ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t| < δ → Psh V (Plane.ofReal (potential t)) := by
  by_cases h : poly x = 0
  · obtain ⟨c,hc⟩ := plateau hx h
    obtain ⟨D,hd,ho,hy⟩ := _root_.mem_nhds_iff.mp hc
    refine ⟨D,ho,hy,1,one_pos,fun t _ ↦ ?_⟩
    refine ((barrier_psh.add (supporting_psh (t*c)) isOpen_univ).mono
      (subset_univ D)).congr ho ?_
    intro z hz
    have e : traceFn z = c * (z 0).re := hd hz
    simp only [Pi.add_apply,Plane.ofReal,potential_apply,supporting,WithBot.coe_add,e,mul_assoc]
  simpa only [shift_real,potential] using (strict_off h).perturb (trace_smooth hx)

def window (t : ℝ) (x : H 2) : Prop :=
  ∃ V : Set (H 2), IsOpen V ∧ x ∈ V ∧ Psh V (Plane.ofReal (potential t))

theorem annulus :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x ∈ sphere (0 : H 2) 1, window t x := by
  let S := {q : ℝ × H 2 | window q.1 q.2}
  have hs : {(0:ℝ)} ×ˢ sphere (0 : H 2) 1 ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    have hx' : x ≠ 0 := by
      intro he
      simp [he] at hx
    obtain ⟨V,ho,hxv,d,hd,hv⟩ := perturb hx'
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (prod_mem_nhds (ball_mem_nhds (0:ℝ) hd) (ho.mem_nhds hxv)) ?_)
    rintro ⟨s,y⟩ ⟨hb,hy⟩
    exact ⟨V,ho,hy,hv s (by simpa [mem_ball,Real.dist_eq] using hb)⟩
  obtain ⟨I,V,hi,_,hi',hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hs
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (hi.mem_nhds (hi' (mem_singleton 0)))
  exact ⟨d,hd,fun t ht x hx ↦ interior_subset (h (a := (t,x))
    ⟨hb (by simpa [mem_ball,Real.dist_eq] using ht),hv hx⟩)⟩

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
