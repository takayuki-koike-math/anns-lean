module

public import ANNS.ChapterIII.KodairaJet

/-! # ANNS III.2.136. The first map of (191) in arbitrary local frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation HolBundle.Presentation.Hodge ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas DefiningIdeal
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} (L : HolBundle.Object A r) (J : DefiningIdeal A.object)


open QuotientCoherence (germAt germAt_res)

variable (M : HolBundle.Object A 1) [T1Space X]


def value (e : M.data.Frame T) (hx : x ∈ T) (t : sec M.sheaf ⊤) : ℂ :=
  A.object.germValue x (coefficient M e hx t 0)

theorem interpolate_values [Finite ι] (p : ι → X) (hi : Function.Injective p)
    (W : ι → Opens X) (e : ∀ i,M.data.Frame (W i)) (hp : ∀ i,p i ∈ W i)
    (hs : J.support ⊆ Set.range p) (hJ : ∀ i,J.atPoint (p i) = maximal A (p i))
    (h₁ : H1Zero (J.tensorWith M.sheaf)) (a : ι → ℂ) :
    ∃ t : sec M.sheaf ⊤, ∀ i,value M (e i) (hp i) t = a i := by
  let f : ∀ i,LocalRing A.object (p i) := fun i =>
    germAt A.object (show p i ∈ (⊤ : Opens X) from trivial)
      (Ringed.constants A.object.space A.object.scalar ⊤ (a i))
  obtain ⟨t,ht⟩ := interpolate_germs J M p hi W e hp hs h₁ f
  refine ⟨t,fun i => ?_⟩
  have h := ht i
  rw [hJ] at h
  have hh := (A.object.germValue_eq_zero _ _).mpr h
  rw [map_sub,sub_eq_zero] at hh
  exact hh.trans (A.object.value_const (U := ⊤) ⟨p i,trivial⟩ (a i))

theorem formula_191_pair {y : X} (hne : x ≠ y) (e : M.data.Frame T) (d : M.data.Frame U)
    (hx : x ∈ T) (hy : y ∈ U)
    (hs : J.support ⊆ {x,y}) (ha : J.atPoint x = maximal A x) (hb : J.atPoint y = maximal A y)
    (h₁ : H1Zero (J.tensorWith M.sheaf)) :
    Function.Surjective (fun t : sec M.sheaf ⊤ => (value M e hx t,value M d hy t)) := by
  rintro ⟨a,b⟩
  let p : Bool → X := Bool.rec x y
  let W : Bool → Opens X := Bool.rec T U
  let E : ∀ i,M.data.Frame (W i) := Bool.rec e d
  have hi : Function.Injective p := by
    intro i j
    cases i <;> cases j
    · exact fun _ => rfl
    · exact fun h => (hne h).elim
    · exact fun h => (hne h.symm).elim
    · exact fun _ => rfl
  have h : J.support ⊆ Set.range p := by
    intro z hz
    rcases hs hz with rfl|h
    · exact ⟨false,rfl⟩
    · exact ⟨true,(h : z = y).symm⟩
  obtain ⟨t,ht⟩ := interpolate_values J M p hi W E (Bool.rec hx hy) h (Bool.rec ha hb)
    h₁ (Bool.rec a b)
  exact ⟨t,Prod.ext (ht false) (ht true)⟩
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
