module

public import Oka.HyperRestriction
public import Oka.HyperBounds

/-! Local boundedness in cohomology and a uniform bound on a neighbourhood of each compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open scoped Topology
universe w
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

def upperOn (u : ℤ) (U : Opens X) : Prop :=
  ∀ i : ℤ, u < i → ZeroOn (coh K i) U

variable (R) in
def locallyBounded : ObjectProperty (DerivedCategory.Plus (SheafOfModules.{0} R)) :=
  fun L => ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ u : ℤ, upperOn L u U

theorem local_of_upper (u : ℤ) [K.IsLE u] : locallyBounded R K := by
  intro x
  refine ⟨⊤,trivial,u,fun i e => zeroOn_iff.mpr ?_⟩
  intro y _
  change y ∉ moduleSupport (coh K i)
  rw [Leray.zero_support.mp (K.isZero_homology_of_isLE u i e)]
  exact notMem_empty _

theorem local_compact (h : locallyBounded R K) {E : Set X} (e : IsCompact E) :
    ∃ U : Opens X, E ⊆ U ∧ ∃ u : ℤ, upperOn K u U := by
  refine e.induction_on (p := fun F => ∃ U : Opens X, F ⊆ U ∧ ∃ u : ℤ, upperOn K u U) ?_ ?_ ?_ ?_
  · exact ⟨⊥,empty_subset _,0,fun _ _ => zeroOn_iff.mpr (fun {_} h => False.elim h)⟩
  · rintro _ _ l ⟨U,i,d,b⟩
    exact ⟨U,l.trans i,d,b⟩
  · rintro _ _ ⟨U,i,u,b⟩ ⟨V,j,v,c⟩
    refine ⟨U ⊔ V,union_subset_union i j,max u v,fun n d => zeroOn_iff.mpr ?_⟩
    intro y r
    rcases r with r|r
    · exact zeroOn_iff.mp (b n (by omega)) r
    · exact zeroOn_iff.mp (c n (by omega)) r
  · intro x _
    obtain ⟨U,r,b⟩ := h x
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds r),U,Subset.rfl,b⟩
end Oka.Grauert.Hyper
