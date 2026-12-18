module

public import ANNS.ChapterIII.ZeroRepresentatives
public import ANNS.ChapterIII.SheafNullstellensatz

/-! # ANNS III.2.37. Set germs, the well-defined zero germ of an ideal and its full vanishing ideal -/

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

abbrev SetGerm (R : LocRingSpC) (x : R.space) := Filter.Germ (𝓝 x) Prop

def setGerm (R : LocRingSpC) (x : R.space) (A : Set R.space) : SetGerm R x :=
  (fun y ↦ y ∈ A : R.space → Prop)

theorem setGerm_eq : setGerm R x A = setGerm R x B ↔ A =ᶠ[𝓝 x] B := by
  rw [setGerm,setGerm,Germ.coe_eq]
  exact ⟨fun h ↦ h.mono fun _ he ↦ iff_of_eq he,fun h ↦ h.mono fun _ he ↦ propext he⟩

def germIdeal (R : LocRingSpC) (x : R.space) (Z : SetGerm R x) : Ideal (LocalRing R x) :=
  Quotient.lift (fun a : R.space → Prop ↦ (vanishing R {y | a y}).atPoint x)
    (by
      intro a b h
      change a =ᶠ[𝓝 x] b at h
      exact vanishing_congr (h.mono fun _ he ↦ iff_of_eq he)) Z

theorem germIdeal_eq (x : R.space) (A : Set R.space) :
    germIdeal R x (setGerm R x A) = (vanishing R A).atPoint x := rfl

def DefinesZeroGerm (I : Ideal (LocalRing R x)) (Z : SetGerm R x) : Prop :=
  ∃ (V : Opens R.space) (hv : x ∈ V) (m : ℕ) (s : Fin m → Sections R.space V),
    generatedAt (R := R) s hv = I ∧ setGerm R x (ZeroSet (R := R) s) = Z

theorem unique_zero_germ (h : IsComplexSpace R) (I : Ideal (LocalRing R x)) :
    ∃! Z, DefinesZeroGerm (R := R) I Z := by
  obtain ⟨V,_,hv,m,s,hs⟩ := generators h.noetherian I (show x ∈ (⊤ : Opens R.space) from trivial)
  refine ⟨_,⟨V,hv,m,s,hs,rfl⟩,?_⟩
  rintro _ ⟨W,hw,k,t,ht,rfl⟩
  exact setGerm_eq.mpr (independent h t s hw hv (ht.trans hs.symm))

def zeroGerm (h : IsComplexSpace R) (I : Ideal (LocalRing R x)) : SetGerm R x :=
  (unique_zero_germ h I).exists.choose

theorem zeroGerm_eq (h : IsComplexSpace R) (s : Fin m → Sections R.space U) (hx : x ∈ U) :
    zeroGerm h (generatedAt (R := R) s hx) = setGerm R x (ZeroSet (R := R) s) :=
  (unique_zero_germ h _).unique (unique_zero_germ h _).exists.choose_spec ⟨U,hx,m,s,rfl,rfl⟩

theorem theorem_2_37 (h : IsComplexSpace R) (I : Ideal (LocalRing R x)) :
    germIdeal R x (zeroGerm h I) = I.radical := by
  obtain ⟨V,_,hv,m,s,rfl⟩ := generators h.noetherian I (show x ∈ (⊤ : Opens R.space) from trivial)
  rw [zeroGerm_eq,germIdeal_eq,formula_157 h s hv]

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
