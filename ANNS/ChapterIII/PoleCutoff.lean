module

public import ANNS.ChapterIII.PoleCriticalSet
public import ANNS.ChapterIII.PoleFunction

/-! # ANNS (375). A smooth function with a fixed tangential Levi form at exceptional points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J 1)
variable {ρ t a : J → J → X → ℂ}
open AnalyticGeometry.Intersection.CurveChange Metric
variable {v : J → S → ℂ} {p q : S → ℂ}
namespace DerivativeCover
variable {P B} (d : DerivativeCover B P v)

def zcoord : H (1+1) →L[ℂ] ℂ :=
  coordOne.toContinuousLinearMap.comp (Slice.first 1 1)

theorem summable_real {ι : Type} (L : Finset ι) {r : ι → X → ℝ}
    (hr : ∀ b, A.RealCOn ∞ (r b) univ) :
    A.RealCOn ∞ (fun y => ∑ b ∈ L, r b y) univ := by
  intro y _
  apply (realC_iff (A.admits_chart y) (A.mem y)).mpr
  exact ContDiffAt.sum (fun b _ => (realC_iff (A.admits_chart y) (A.mem y)).mp
    (hr b y trivial))

theorem exists_cut [T2Space X] (z : S) :
    ∃ χ : X → ℝ, A.RealCOn ∞ χ univ ∧
      (∀ y ∈ d.exceptions, y ≠ z → ∀ᶠ x in 𝓝 y.val, χ x = 0) ∧
      ∀ᶠ x in 𝓝 z.val, χ x = ‖zcoord ((P.frame (d.index z)).e x)‖ ^ 2 := by
  let W := (Subtype.val '' ((d.exceptions.erase z : Finset S) : Set S))ᶜ
  have ho : IsOpen W :=
    (((d.exceptions.erase z).finite_toSet.image Subtype.val).isClosed).isOpen_compl
  have hw : z.val ∈ W := by
    rintro ⟨y,hy,e⟩
    exact (Finset.mem_erase.mp hy).1 (Subtype.ext e)
  let a := P.frame (d.index z)
  have hs : z.val ∈ a.e.source := P.inside _ (d.mem z)
  obtain ⟨χ,hχ,_,ht,he⟩ := smooth_cutoff a.admitted hs ho hw
    (q := fun v => ‖zcoord v‖ ^ 2) ((contDiff_norm_sq ℝ).comp
      (zcoord.restrictScalars ℝ).contDiff)
  refine ⟨χ,hχ,?_,?_⟩
  · intro y hy hn
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => ht h
      ⟨y,Finset.mem_erase.mpr ⟨hn,hy⟩,rfl⟩)
  filter_upwards [a.e.open_source.eventually_mem hs,(a.e.continuousAt hs).eventually he] with x hx h
  simpa only [Function.comp_apply,a.e.left_inv hx] using h

theorem cutoff [T2Space X] :
    ∃ χ : X → ℝ, A.RealCOn ∞ χ univ ∧
    ∀ z ∈ d.exceptions, ∀ᶠ x in 𝓝 z.val,
      χ x = ‖zcoord ((P.frame (d.index z)).e x)‖ ^ 2 := by
  choose r hr hn he using d.exists_cut
  refine ⟨_,summable_real d.exceptions hr,?_⟩
  intro z hz
  have h : ∀ᶠ x in 𝓝 z.val, ∀ y ∈ d.exceptions, y ≠ z → r y x = 0 := by
    apply (eventually_all_finite d.exceptions.finite_toSet).mpr
    intro y _
    by_cases e : y = z
    · exact Eventually.of_forall fun _ h => (h e).elim
    exact (hn y z hz (Ne.symm e)).mono fun _ t _ => t
  filter_upwards [h,he z] with x h' hx
  rw [Finset.sum_eq_single_of_mem z hz h',hx]

end DerivativeCover

end ANNS.ChapterIII.UedaLevi
