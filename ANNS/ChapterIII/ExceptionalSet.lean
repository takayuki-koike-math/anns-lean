module

public import ANNS.ChapterIII.FinitePresentation
public import ANNS.ChapterIII.SheetEmbedding

/-! # ANNS III.2.43. The exceptional set is a proper analytic subset of the base manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open ComplexGeometry ComplexGeometry.Atlas TopologicalSpace

namespace Parametrized

variable {U : Set (Space m)} {A : Set (Space n)} {f : Space n → Space m}
    {d : Space m → ℂ} {q : ℕ} (h : Parametrized f A U d q)

def base (h : Parametrized f A U d q) : Opens (Space m) := ⟨U,h.data.base⟩
def exceptional (h : Parametrized f A U d q) : Set h.base := {x | d x = 0}

theorem analytic_exception : (domain h.base).AnalyticSubset h.exceptional := by
  let g : (domain h.base).Ring ⊤ := (domain h.base).ofGood ⊤ (fun x ↦ d x)
    (fun x _ ↦ (domain_iff (u := d) (fun _ ↦ rfl)).mpr (h.data.analytic x x.property))
  intro p
  refine ⟨⊤,trivial,1,fun _ ↦ g,fun x ↦ ?_⟩
  exact ⟨fun hx _ ↦ hx,fun hx ↦ hx 0⟩

theorem exceptional_ne : h.exceptional ≠ Set.univ := by
  obtain ⟨p,hp,hn⟩ := h.proper_exception
  exact fun he ↦ hn (show (⟨p,hp⟩ : h.base) ∈ h.exceptional by rw [he]; trivial)

theorem base_complement : (Subtype.val : h.base → Space m) '' h.exceptionalᶜ = away U d := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.property,hz⟩
  exact fun hp ↦ ⟨⟨p,hp.1⟩,hp.2,rfl⟩

theorem source_complement :
    overSet f A (away U d) = A \ f ⁻¹' (Subtype.val '' h.exceptional) := by
  ext z
  constructor
  · rintro ⟨hz,_,hne⟩
    exact ⟨hz,fun ⟨x,hx,hxz⟩ ↦ hne (hxz ▸ (show d x.val = 0 from hx))⟩
  rintro ⟨hz,hn⟩
  exact ⟨hz,h.maps hz,fun h' ↦ hn ⟨⟨f z,h.maps hz⟩,h',rfl⟩⟩

include h in
theorem regular : RegularProjection f A (away U d) := h.data.regular_projection

end Parametrized

end ANNS.ChapterIII.Parametrization
