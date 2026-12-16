module

public import ANNS.ChapterII.FineRestriction

/-! # ANNS II.3.66. Locally constant integer and complex scalars in the smooth function sheaf -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

namespace FunctionRegularity
open SheafModules
open scoped ContDiff Manifold

variable (X : TopCat.{u})

def localValues (A : Subring ℂ) : FunctionRegularity X where
  good f x := f x ∈ A ∧ ∀ᶠ y in 𝓝 x, f y = f x
  zero _ := ⟨A.zero_mem,Filter.Eventually.of_forall fun _ ↦ rfl⟩
  one _ := ⟨A.one_mem,Filter.Eventually.of_forall fun _ ↦ rfl⟩
  add h k := ⟨A.add_mem h.1 k.1,(h.2.and k.2).mono fun _ he ↦ congrArg₂ (· + ·) he.1 he.2⟩
  mul h k := ⟨A.mul_mem h.1 k.1,(h.2.and k.2).mono fun _ he ↦ congrArg₂ (· * ·) he.1 he.2⟩
  neg h := ⟨A.neg_mem h.1,h.2.mono fun _ he ↦ congrArg Neg.neg he⟩

def integers := localValues X (Int.castRingHom ℂ).range
def complexConstants := localValues X ⊤

variable {X} (P Q : FunctionRegularity X)
    (h : ∀ (f : X → ℂ) (x : X), P.good f x → Q.good f x)

include h in
theorem monotone_ring (U : Opens X) : P.ring U ≤ Q.ring U := by
  intro f hf x
  obtain ⟨V,hv,i,g,hg⟩ := (show P.represents.sheafify.pred f from hf) x
  exact ⟨V,hv,i,g,fun y ↦ ⟨h _ _ (hg y).1,(hg y).2⟩⟩

include h in
def inclusion : P.sheaf ⟶ Q.sheaf where
  hom := { app := fun U ↦ RingCat.ofHom (Subring.inclusion (monotone_ring P Q h U.unop))
           naturality := fun _ _ _ ↦ rfl }

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : TopCat.{u}) [ChartedSpace H X]

def localToSmooth (A : Subring ℂ) : (localValues X A).sheaf ⟶ (smoothFunctions I X).sheaf :=
  inclusion _ _ fun f x hf ↦
    (contMDiffAt_const (c := f x)).congr_of_eventuallyEq hf.2

theorem remark_3_66_smooth [FiniteDimensional ℝ E] [IsManifold I ∞ X]
    [T2Space X] [SigmaCompactSpace X] (A : Subring ℂ)
    (F : SheafOfModules.{u} (smoothFunctions I X).sheaf) :
    let G := (SheafOfModules.restrictScalars (localToSmooth I X A)).obj F
    IsFine _ G ∧ IsSoft _ G ∧ ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology X _ ⊤ q).obj G) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  exact remark_3_66 _ _ F (example_3_64_smooth I X F).1

end FunctionRegularity

end ANNS.ChapterII
