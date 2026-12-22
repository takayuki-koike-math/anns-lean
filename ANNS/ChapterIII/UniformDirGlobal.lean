module

public import ANNS.ChapterIII.UniformDirOverlap
public import ANNS.ChapterIII.UniformContinue

/-! # ANNS III.2.176. Eliminating all periods of the projected field on a simply connected surface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

namespace Source

variable {H : X → ℂ} (L : D.Source p H)


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable [T2Space X] [ParacompactSpace X] [SimplyConnectedSpace X] {Y : D.Hilbert}

include L in
theorem globalize (h : Correct D p H Y) : ∃ k,Patch D p H Y univ k := by
  choose S hx ho u hu using L.local_correction h
  obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover S ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_of_mem_nhds (hx x)⟩)
  let O : ℕ → Opens (TopCat.of X) := fun i => ⟨S (a i),ho _⟩
  have hall (x : X) : ∃ i,x ∈ S (a i) := mem_iUnion.mp (ha (mem_univ x))
  have hO : iSup O = ⊤ := by
    apply top_unique
    exact fun x _ => Opens.mem_iSup.mpr (hall x)
  have hc : Continuation.Compatible (M:=TopCat.of X) O (u ∘ a) := by
    intro i j x hi hj
    exact (hu _).locally_constant (hu _) (ho _) (ho _) ⟨hj,hi⟩
  obtain ⟨k,hk⟩ := Continuation.glue (M:=TopCat.of X) A.locally_contractible hO hc
  have he (x : X) : ∃ i, x ∈ S (a i) ∧ ∃ c : ℂ,k =ᶠ[𝓝 x] fun y => u (a i) y - c := by
    obtain ⟨i,hi⟩ := hall x
    exact ⟨i,hi,hk _ _ hi⟩
  refine ⟨k,fun x _ => ?_,fun x _ hn => ?_,fun _ => ?_,?_⟩
  · obtain ⟨i,hi,c,e⟩ := he x
    exact (((hu _).smooth x hi).sub (C.const D c)).congr e.symm
  · obtain ⟨i,hi,c,e⟩ := he x
    apply (((hu _).regular x hi hn).subtract
      (show A.Good (fun _ => c) x from analyticAt_const)).congr
    filter_upwards [e] with y hy
    simp [hy,add_sub_assoc]
  · obtain ⟨i,hi,c,e⟩ := he p
    exact (((hu _).atPole hi).subtract (show A.Good (fun _ => c) p from analyticAt_const)).congr e.symm
  rw [Measure.restrict_univ]
  have h₁ (i : ℕ) : ∀ᵐ x ∂D.μ,x ∈ S (a i) →
      D.grad (fun y => (u (a i) y).re) x = Y x :=
    (ae_restrict_iff' (ho _).measurableSet).mp (hu _).agrees
  filter_upwards [ae_all_iff.mpr h₁] with x h₂
  obtain ⟨i,hi,c,e⟩ := he x
  have h₃ : (fun x => (k x).re) =ᶠ[𝓝 x] (fun x => (u (a i) x).re) - fun _ => c.re :=
    e.mono fun _ h => congrArg Complex.re h
  rw [D.grad_congr h₃,grad_sub ((hu _).smooth x hi).re (C.const D _),D.grad_const,sub_zero]
  exact h₂ i hi

end Source

end Surface

end ANNS.ChapterIII.Uniformization
