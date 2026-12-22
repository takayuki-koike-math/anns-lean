module

public import ANNS.ChapterIII.KazamaChartFunctions

/-! # ANNS III.2.199. The two open sets and their intersection are Stein -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (C : Cell a)

theorem compact_in_chart {L : Set (ℂ × ℂ)} (k : IsCompact L) (l : L ⊆ C.D)
    {S : Set (region A hu C)} (s : IsClosed S) (m : MapsTo (chartPoint A hu C) S L) :
    IsCompact S := by
  let f : L → region A hu C := fun x => ⟨π A hu x.val,in_region A hu C (l x.property)⟩
  have b : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp ((π_cont A hu).mono (l.trans C.sub))).subtype_mk _
  let _ := isCompact_iff_compactSpace.mp k
  refine (isCompact_range b).of_isClosed_subset s ?_
  intro v hv
  exact ⟨⟨chartPoint A hu C v,m hv⟩,Subtype.ext (chartPoint_eq A hu C v)⟩

theorem cell_stein {D E : Set ℂ} (d : C.D = D ×ˢ E) : SteinSpace (geo A hu C) := by
  refine ⟨?_,separates A hu C⟩
  intro K k
  have i (x : ℂ × ℂ) (h : x ∈ C.D) : x.1 ∈ D ∧ x.2 ∈ E := by rw [d] at h;exact h
  obtain ⟨b,t⟩ := hull_coord A hu C (F:=Prod.fst) (D:=D) (fun _ _ => analyticAt_fst)
    (fun x hx => (i x hx).1) K k
  obtain ⟨g,z⟩ := hull_coord A hu C (F:=Prod.snd) (D:=E) (fun _ _ => analyticAt_snd)
    (fun x hx => (i x hx).2) K k
  refine compact_in_chart A hu C (b.prod g) (by rw [d];exact Set.prod_mono t z)
    (hull_isClosed (Contraction.open_complex (complexSpace A hu) _) K) ?_
  exact fun x hx => ⟨subset_closure ⟨x,hx,rfl⟩,subset_closure ⟨x,hx,rfl⟩⟩

theorem first_stein (U : Opens ℂ) :
    SteinSpace ((atlas A hu).object.restrict (firstRegion A hu U)) :=
  cell_stein A hu (firstCell A U) (D:=annulus A.l A.M) (E:=U) rfl

theorem second_stein (U : Opens ℂ) :
    SteinSpace ((atlas A hu).object.restrict (secondRegion A hu U)) :=
  cell_stein A hu (secondCell A U) (D:=annulus A.m A.top) (E:=U) rfl

theorem joint_stein (U : Opens ℂ) :
    SteinSpace ((atlas A hu).object.restrict (region A hu (joint A U))) := by
  refine cell_stein A hu (joint A U) (D:=annulus A.m A.M ∪ annulus A.l A.h) (E:=U) ?_
  exact Set.union_prod.symm

theorem intersection_stein (c : Circular U) :
    SteinSpace ((atlas A hu).object.restrict (intersection A hu U)) := by
  rw [intersection_eq A hu c]
  exact joint_stein _ _ _

end ANNS.ChapterIII.Kazama.Suspension
