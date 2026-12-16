module

public import Oka.GenerationSeparation

/-! On a holomorphically convex reduced space, failure of generation is exactly failure of separation. Over compacta in the reduction the generators can be chosen simultaneously. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Remmert FibrePairs Thickening Oka.Grauert.Convexity
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

include a b

theorem exceptional_subset (g : Map A B f) (h : IsProperMap f) :
    exceptional f univ ⊆ Leray.exceptionalSet A := by
  intro x hx
  obtain ⟨y,⟨⟨_,e⟩,d⟩⟩ := occurs_off a b g (analytic_univ A) (SteinFactor.on_univ h) hx
  refine ⟨y,Ne.symm d,fun s => ?_⟩
  have z := e ⊤ trivial trivial trivial trivial (action (quotientMap A univ) ⊤ s)
  exact (value_map (A := A) (E := univ) (U := ⊤) ⟨y,trivial⟩ trivial s).symm.trans
    (z.symm.trans (value_map (A := A) (E := univ) (U := ⊤) ⟨x,trivial⟩ trivial s))

include u H in
theorem proper_locus (h : IsProperMap f) :
    failure R univ = Leray.exceptionalSet A :=
  Subset.antisymm ((failure_le u a b H (analytic_univ A) (SteinFactor.on_univ h)).trans
    (exceptional_subset a b g h)) (exceptional_le_failure T a)

omit b
variable (h : Convex A)
include h

theorem convex_locus : failure A.R univ = Leray.exceptionalSet A := by
  have := locally_compact h
  have := countable h
  exact proper_locus (liftReduced (Convexity.projection h a)) a (Convexity.atlas h a) (Convexity.stein h a) (Convexity.proper h)

theorem compact_A {N : SheafOfModules.{0} A.R} (hn : Coherent A.R N)
    (hk : IsCompact K) (he : Disjoint K (Leray.exceptionalSet A)) :
    ∃ (J : Type) (_ : Fintype J) (s : J → Sec N ⊤) (U : Opens X), K ⊆ U ∧
      Generates N (fun i => rst N (le_top (a := U)) (s i)) := by
  have := locally_compact h
  have := countable h
  exact on_compact (liftReduced (Convexity.projection h a)) a (Convexity.atlas h a) (Convexity.stein h a)
    (properSupport_of_proper (Convexity.proper h) N) hn hk (he.mono_right
      ((monotone (subset_univ _)).trans (exceptional_subset a (Convexity.atlas h a)
        (Convexity.projection h a) (Convexity.proper h))))

omit h in
theorem one_convex_iff : Leray.OneConvex A ↔ Convex A ∧ IsCompact (failure A.R univ) := by
  rw [Leray.compact_iff a]
  exact and_congr_right fun h => by rw [convex_locus a h]
end Oka.Grauert.Generation
