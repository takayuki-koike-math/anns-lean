module

public import ANNS.ChapterIII.OpenZeros
public import ANNS.ChapterIII.OpenMittagLeffler

/-! # ANNS III.2, pp. 515 and 517–518. The Weierstrass and Mittag–Leffler theorems in the plane. -/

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

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard ANNS.ChapterIII.FiberExpansion.CechOne
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {ι : Type}
  {V : ι → Opens X} {P : ι → X → ℂ} {x : X}

open Atlas

theorem units_vanish [T2Space X] [SecondCountableTopology X] [ContractibleSpace X]
    [NoncompactSpace X] (b : M.Pure 1) : Subsingleton (M.units.H 1) := by
  let _ := contractible_picard b
  exact (picIso M.object).surjective.subsingleton

variable {S : Set ℂ}

/-- The entire-function form on p. 518. The zero set is exact, and the multiplicities
are the orders of mathlib's analytic germs. -/
theorem weierstrass (hc : IsClosed S) (hd : IsDiscrete S) (n : S → ℕ)
    (hn : ∀ i,0 < n i) :
    ∃ f : ℂ → ℂ,Differentiable ℂ f ∧ (∀ z,f z = 0 ↔ z ∈ S) ∧
      ∀ i : S,analyticOrderAt f i.val = n i :=
  plane_zeros_of_vanishing (units_vanish line_pure) hc hd n hn

theorem plane_mittag_leffler (hc : IsClosed S) (hd : IsDiscrete S) (n : S → ℕ)
    (a : ∀ i,Fin (n i) → ℂ) :
    ∃ f : ℂ → ℂ,Meromorphic f ∧ (∀ z ∉ S,AnalyticAt ℂ f z) ∧
      ∀ i : S,AnalyticAt ℂ (f - principalPart i.val (a i)) i.val := by
  let p := fun i : S => principalPart i.val (a i)
  have h (i : S) : ∀ᶠ z in 𝓝[≠] i.val,line.Good (p i) z :=
    (meromorphic_part i.val (a i) i.val).eventually_analyticAt.mono
      fun _ he => line_good.mpr he
  obtain ⟨f,hf,hh⟩ := prescribed (hol_vanish line_pure 1 one_pos) hc hd h
  refine ⟨f,fun z => ?_,fun x hx => line_good.mp (hf x hx),fun i => line_good.mp (hh i)⟩
  by_cases hz : z ∈ S
  · let i : S := ⟨z,hz⟩
    have he := (line_good.mp (hh i)).meromorphicAt.add (meromorphic_part i.val (a i) i.val)
    change MeromorphicAt (f - p i + p i) z at he
    rwa [sub_add_cancel] at he
  exact (line_good.mp (hf z hz)).meromorphicAt

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
