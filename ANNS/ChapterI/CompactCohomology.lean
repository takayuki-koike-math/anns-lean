module

public import ANNS.ChapterI.StrictLFFiniteCodimension

/-! # The diagram argument in Mini-Exercise I.6.57

As in Appendix p. 837, write E and F for the two cycle spaces, S for
the source boundaries and b for the target boundary map. Surjectivity
on cohomology makes (-r,b) surjective. `CompactCohomologyFinite` supplies
I.6.57(ii) from the proved Schwartz theorem; `CompactCohomologyDiagram`
constructs the comparison directly from the original commuting diagram.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.CompactCohomology

variable {A E F : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
variable [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
variable (r : E →L[ℂ] F) (S : Submodule ℂ E) (b : A →L[ℂ] F)
variable (h : S ≤ b.range.comap r.toLinearMap)

/-- The actual continuous map between the kernel/image quotients. -/
def inducedMap : (E ⧸ S) →L[ℂ] (F ⧸ b.range) :=
  S.liftQL (b.range.mkQL.comp r) (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (h hx))

/-- The map T(x,y) = -r(x)+b(y) in I.6.57. -/
def transfer : E × A →L[ℂ] F := (-r).coprod b

/-- I.6.57(i), the exact quotient-representative argument from the Appendix. -/
theorem transfer_surjective (hsurj : Surjective (inducedMap r S b h)) :
    Surjective (transfer r b) := by
  intro z
  obtain ⟨q, hq⟩ := hsurj (b.range.mkQ z)
  obtain ⟨x, rfl⟩ := S.mkQ_surjective q
  have hx : r x - z ∈ b.range := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change b.range.mkQ (r x - z) = 0
    rw [map_sub]
    change b.range.mkQ (r x) = b.range.mkQ z at hq
    rw [hq, sub_self]
  obtain ⟨y, hy⟩ := hx
  change b y = r x - z at hy
  refine ⟨(-x, -y), ?_⟩
  change -r (-x) + b (-y) = z
  rw [map_neg, neg_neg, map_neg, hy]
  abel

/-- The perturbation K from I.6.57(ii), before the compactness argument. -/
def perturbation : E × A →L[ℂ] F := r.comp (ContinuousLinearMap.fst ℂ E A)

/-- T+K is just the boundary map on the second factor. -/
theorem transfer_add_perturbation : transfer r b + perturbation (A := A) r =
    b.comp (ContinuousLinearMap.snd ℂ E A) := by
  apply ContinuousLinearMap.ext
  intro p
  change (-r p.1 + b p.2) + r p.1 = b p.2
  abel

/-- The range appearing after Schwartz's theorem is exactly the target boundaries. -/
theorem transfer_add_perturbation_range :
    (transfer r b + perturbation (A := A) r).range = b.range := by
  rw [transfer_add_perturbation]
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(0, a), rfl⟩

end ANNS.CompactCohomology
