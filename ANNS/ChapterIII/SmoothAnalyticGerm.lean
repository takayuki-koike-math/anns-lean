module

public import ANNS.ChapterIII.ReductionRegularSet

/-! # ANNS III.2.47. Dimension and irreducibility of a smooth analytic germ -/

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

namespace SmoothLocus

theorem At.dimension (hx : At R A x n) :
    Dimension.ofGerm R x (setGerm R x A) = n := by
  obtain ⟨p,rfl,hm⟩ := hx
  exact (Dimension.closed_germ (R := R) A p).symm.trans (Dimension.smooth hm)

theorem At.prime (hx : At R A x n) : (germIdeal R x (setGerm R x A)).IsPrime := by
  obtain ⟨p,rfl,hm⟩ := hx
  rw [germIdeal_eq,← (vanishing R A).germRestrict_ker p]
  let : IsDomain ((vanishing R A).presheaf.stalk p) := Components.domain ⟨n,hm⟩
  exact RingHom.ker_isPrime _

theorem At.irreducible (hx : At R A x n) (h : IsComplexSpace R)
    (ha : Branches.Analytic R x (setGerm R x A)) :
    Branches.Irreducible R x (setGerm R x A) :=
  Branches.of_prime h ha hx.prime

end SmoothLocus

namespace Branches

variable {X : Type} [TopologicalSpace X] {L : Atlas X} {P : Set X} {p : X}

theorem of_good {g : Fin n → X → ℂ} (h : ∀ i, L.Good (g i) p)
    (e : ∀ᶠ y in 𝓝 p, y ∈ P ↔ ∀ i, g i y = 0) :
    Analytic L.object p (setGerm L.object p P) := by
  obtain ⟨W,hw,ho,hp⟩ := mem_nhds_iff.mp ((eventually_all.mpr
    (fun i ↦ (h i).near)).and e)
  let V : Opens X := ⟨W,ho⟩
  let s (i : Fin n) := L.ofGood V (g i) (fun _ hy ↦ (hw hy).1 i)
  refine equations_iff.mpr ⟨V,hp,n,s,fun y ↦ ?_⟩
  refine (hw y.property).2.trans (forall_congr' fun i ↦ ?_)
  rw [Atlas.value]
  rfl

theorem of_good_single {g : X → ℂ} (h : L.Good g p) (e : ∀ᶠ y in 𝓝 p, y ∈ P ↔ g y = 0) :
    Analytic L.object p (setGerm L.object p P) := by
  apply of_good (g := fun _ : Fin 1 ↦ g) (fun _ ↦ h)
  simpa using e

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
