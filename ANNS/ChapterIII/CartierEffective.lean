module

public import ANNS.ChapterIII.CartierLocal

/-! # ANNS III.2.67. Effectivity and holomorphic representatives on every trivializing open set -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

theorem effective_at {D : Divisor R} (hD : Effective D) (x : R.space) :
    ∃ a : (LocalRing R x)⁰, positive a.property = value R x D := by
  obtain ⟨U,hx,a,ha,hf⟩ := hD x
  let p : U := ⟨x,hx⟩
  refine ⟨⟨_,ha p⟩,?_⟩
  have he := defines_iff.mp hf p
  change cl _ (atUnit R p (liftUnit ha)) = _ at he
  rw [at_lift] at he
  exact he

theorem holomorphic_of_positive {S : Type} [CommRing S] {u : (FractionRing S)ˣ}
    {a : S} (ha : a ∈ S⁰) (he : cl S u = positive ha) : u.val ∈ range (embed S) := by
  obtain ⟨b,hb⟩ := class_eq.mp he
  have hk : unitMap S b * unitOf ha = u := by rw [hb,div_mul_cancel]
  exact ⟨b.val * a,(map_mul _ _ _).trans (congrArg Units.val hk)⟩

theorem Defines.holomorphic {D : Divisor R} {f : (M R U)ˣ} (hf : Defines D f)
    (hD : Effective D) : Holomorphic f.val := by
  apply (holomorphic_iff _).mpr
  intro p
  obtain ⟨a,ha⟩ := effective_at hD p.val
  exact holomorphic_of_positive a.property ((defines_iff.mp hf p).trans ha.symm)

theorem effective_iff {D : Divisor R} :
    Effective D ↔ ∀ x : R.space, ∃ a : (LocalRing R x)⁰, positive a.property = value R x D := by
  refine ⟨effective_at,fun hp x ↦ ?_⟩
  obtain ⟨U,hx,f,hf⟩ := local_equation D x
  have hs : Holomorphic f.val := by
    apply (holomorphic_iff _).mpr
    intro p
    obtain ⟨a,ha⟩ := hp p.val
    exact holomorphic_of_positive a.property ((defines_iff.mp hf p).trans ha.symm)
  obtain ⟨a,ha⟩ := hs
  have hr : Regular R a := (unit_incl a).mp (ha.symm ▸ f.isUnit)
  exact ⟨U,hx,a,hr,(show liftUnit hr = f from Units.ext ha).symm ▸ hf⟩

theorem principal_effective_iff (f : (M R ⊤)ˣ) :
    Effective (principal R ⊤ f) ↔ Holomorphic f.val := by
  refine ⟨(show Defines (principal R ⊤ f) f from rfl).holomorphic,fun hf ↦ ?_⟩
  obtain ⟨a,ha⟩ := hf
  have hr : Regular R a := (unit_incl a).mp (ha.symm ▸ f.isUnit)
  exact fun _ ↦ ⟨⊤,trivial,a,hr,congrArg (principal R ⊤) (Units.ext ha)⟩

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
