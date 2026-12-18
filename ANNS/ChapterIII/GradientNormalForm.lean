module

public import ANNS.ChapterIII.MonomialValue

/-! # ANNS III.2.57 and III.2.71. From a normal crossing of a global equation to the analytic normal chart of III.2.57. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

namespace GradientBridge

open Crossings Principal Along ANNS.ChapterIII ANNS.ChapterIII.Gradient

variable {F : H n → ℂ} {a : H n}

open LocalEquation

theorem section_form (i : model D ⟶ R) (p : D) (t : Sections R.space ⊤)
    {s : Finset (Fin n)} (hc : InChart (zeros (Along.Family.ofSection R t)) i p s) :
    ∃ (d : Fin n → ℕ) (u : H n → ℂ), AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : H n), ∃ q : D, q.val - p.val = z ∧
        R.germValue (i.val.base q) (globalGerm R (i.val.base q) t) =
          u z * Gradient.Monomial.value d z := by
  let α := mult i p (Along.Family.ofSection R t)
  have h : Associated (globalGerm (model D) p (LocalCoordinates.pull i t))
      (globalGerm (model D) p (monomial p s α)) := by
    rw [← local_global]
    exact hc.monomial.2
  have hp : p ∈ (⊤ : Opens (model D).space) := trivial
  obtain ⟨W,j,k,hw,w,he⟩ := unit_equation hp hp h
  obtain ⟨ha,hv⟩ := unit_analytic hw w
  refine ⟨fill s α,multiplier p w.val,ha,hv,?_⟩
  filter_upwards [near p hw] with z hz
  obtain ⟨q,rfl⟩ := hz
  exact ⟨q.val,rfl,(value_pull i q.val t).symm.trans (evaluate he q)⟩

theorem normal_chart (π : R ⟶ model D) (t : Sections R.space ⊤)
    (ht : ∀ q : R.space, R.germValue q (globalGerm R q t) = F (π.val.base q).val)
    (hc : NormalAt R (zeros (Along.Family.ofSection R t)) x) :
    NormalChart (fun p ↦ (π.val.base p).val) F x := by
  obtain ⟨b,s,_,hb⟩ := hc
  obtain ⟨d,u,ha,hu,he⟩ := section_form b.i b.center t hb
  refine ⟨b.dim,centered b,mem_centered b,at_center b,projection π b,d,u,ha,hu,?_⟩
  filter_upwards [he] with z hz
  obtain ⟨q,rfl,hq⟩ := hz
  rw [centered_symm]
  exact (ht _).symm.trans hq

end GradientBridge

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
