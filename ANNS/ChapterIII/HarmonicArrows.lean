module

public import ANNS.ChapterIII.HarmonicSheaves

/-! # ANNS III.2.78. The maps c ↦ (c,−c) and (f,g) ↦ f+g of (170). -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {U V : Opens X} {x : X} {f g : X → ℂ}

open GermCondition

def ι : ℂ →ₗ[ℂ] ℂ × ℂ := LinearMap.id.prod (-LinearMap.id)
def q : (ℂ × ℂ) →ₗ[ℂ] ℂ := LinearMap.fst _ _ _ + LinearMap.snd _ _ _

theorem local_ext {c : U → ℂ} (hc : IsLocallyConstant c) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, extZero c y = extZero c x := by
  let u : U := ⟨x,hx⟩
  have h := U.isOpen.isOpenMap_subtypeVal _ (IsLocallyConstant.iff_isOpen_fiber.mp hc (c u))
  filter_upwards [h.mem_nhds (show x ∈ _ from ⟨u,rfl,rfl⟩)] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  rw [extZero_eq c v,extZero_eq c u]
  exact hv

theorem ι_mem (A : Atlas X) {U : Opens X} {c : U → ℂ} (hc : (constants X).pred c) :
    (pairs A).functions.pred (ι ∘ c) := by
  apply ((pairs A).section_iff (g := ι ∘ extZero c)
    (fun y ↦ congrArg ι (extZero_eq c y))).mpr
  intro x hx
  have h : (pairs A).holds (fun _ ↦ ι (extZero c x)) x :=
    ⟨(show A.Good (fun _ ↦ extZero c x) x from analyticAt_const),
      (show A.Good (fun _ ↦ conj (-(extZero c x))) x from analyticAt_const)⟩
  exact (pairs A).congr h ((local_ext hc hx).mono fun _ he ↦ congrArg ι he.symm)

theorem q_mem (A : Atlas X) {U : Opens X} {s : U → ℂ × ℂ} (hs : (pairs A).functions.pred s) :
    (pluriharmonic A).functions.pred (q ∘ s) := by
  apply ((pluriharmonic A).section_iff (g := q ∘ extZero s)
    (fun y ↦ congrArg q (extZero_eq s y))).mpr
  exact fun x hx ↦ (hs x hx).1.pluri.add (hs x hx).2.pluri

def inc (A : Atlas X) : (constants X).sheaf ⟶ (pairs A).functions.sheaf :=
  (constants X).map _ ι (ι_mem A)

def add (A : Atlas X) : (pairs A).functions.sheaf ⟶ (pluriharmonic A).functions.sheaf :=
  (pairs A).functions.map _ q (q_mem A)

def abInc (A : Atlas X) : GX X ℂ ⟶ (pairs A).functions.ab :=
  (constants X).abMap _ ι (ι_mem A)

def abAdd (A : Atlas X) : (pairs A).functions.ab ⟶ (pluriharmonic A).functions.ab :=
  (pairs A).functions.abMap _ q (q_mem A)

theorem q_ι (c : ℂ) : q (ι c) = 0 := add_neg_cancel c

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
