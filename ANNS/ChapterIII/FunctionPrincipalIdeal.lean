module

public import ANNS.ChapterIII.GradientNormalForm
public import ANNS.ChapterIII.GlobalEquations

/-! # ANNS III.2.57 and III.2.71. A single analytic function on a ball and its coherent ideal. -/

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

variable (hf : AnalyticOnNhd ℂ F (D : Set (H n)))

def sectionOf (hf : AnalyticOnNhd ℂ F (D : Set (H n))) : Sections (model D).space ⊤ :=
  (Atlas.domain D).ofGood ⊤ (fun z ↦ F z.val) (fun z _ ↦
    (Atlas.domain_iff (u := F) (fun _ ↦ rfl)).mpr (hf z.val z.property))

theorem section_value (q : D) :
    (model D).germValue q (globalGerm (model D) q (sectionOf hf)) = F q.val :=
  Atlas.value (A := Atlas.domain D) (W := ⊤) (sectionOf hf) ⟨q,trivial⟩

def principal (hf : AnalyticOnNhd ℂ F (D : Set (H n))) : DefiningIdeal (model D) :=
  DefiningIdeal.generated (R := model D) (fun _ : Fin 1 ↦ sectionOf hf)

theorem principal_coherent : (principal hf).IsCoherent :=
  DefiningIdeal.generated_coherent _ (example_2_31_i (example_2_3_domain D)).coherent

theorem principal_support (q : D) :
    q ∈ (principal hf).support ↔ F q.val = 0 := by
  rw [principal,DefiningIdeal.generated_support,← section_value hf q]
  exact ⟨fun h ↦ h 0,fun h _ ↦ h⟩

theorem nonzero (hd : IsPreconnected (D : Set (H n))) (ha : a ∈ D)
    (hn : ¬ (∀ᶠ y in 𝓝 a, F y = 0)) : NonzeroOnComponents (principal hf) := by
  have he : ∃ q : D, F q.val ≠ 0 := by
    by_contra! hh
    apply hn
    filter_upwards [D.isOpen.mem_nhds ha] with y hy
    exact hh ⟨y,hy⟩
  obtain ⟨q,hq⟩ := he
  have : PreconnectedSpace (model D).space := isPreconnected_iff_preconnectedSpace.mp hd
  intro p
  refine ⟨q,isPreconnected_univ.subset_connectedComponent (mem_univ p) (mem_univ q),?_⟩
  rw [(principal hf).off_support ((principal_support hf q).not.mpr hq)]
  exact top_ne_bot

end GradientBridge

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
