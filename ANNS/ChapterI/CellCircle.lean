module

public import ANNS.ChapterI.CellComparison
public import ANNS.ChapterI.CirclePowerCovering
public import ANNS.ChapterI.TorusLattice

/-! # Descending an actual loop to an attaching circle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {U V : Set X} {w v : (I → X) → G} {p : I → X} {a b c : I}

def once : C(I,Circle) := (integerLoop 1).toContinuousMap

theorem once_apply (t : I) : once t = circleCover t := by
  change circleCover (((1 : ℤ) : ℝ) * t) = _
  simp

theorem once_quotient : IsQuotientMap once := by
  apply once.continuous.isClosedMap.isQuotientMap once.continuous
  intro z
  obtain ⟨x,rfl⟩ := circleCover_surjective z
  refine ⟨⟨Int.fract x,Int.fract_nonneg x,(Int.fract_lt_one x).le⟩,?_⟩
  rw [once_apply]
  exact ((circleCover_eq_iff _ _).mpr ⟨⌊x⌋,(Int.fract_add_floor x).symm⟩).symm

theorem once_factors {o : X} (p : Path o o) : FactorsThrough p once := by
  intro s t h
  rw [once_apply,once_apply,circleCover_eq_iff] at h
  obtain ⟨m,hm⟩ := h
  have h₁ : (-1 : ℝ) ≤ m := by linarith [s.property.1,t.property.2]
  have h₂ : (m : ℝ) ≤ 1 := by linarith [s.property.2,t.property.1]
  have h₃ : (-1 : ℤ) ≤ m := by exact_mod_cast h₁
  have h₄ : m ≤ 1 := by exact_mod_cast h₂
  interval_cases m
  · norm_num at hm
    rw [show s = 0 from Subtype.ext (show (s : ℝ) = 0 by linarith [t.property.2,s.property.1]),
      show t = 1 from Subtype.ext (show (t : ℝ) = 1 by linarith [t.property.2,s.property.1]),p.source,p.target]
  · norm_num at hm; exact congrArg p (Subtype.ext hm)
  · norm_num at hm
    rw [show s = 1 from Subtype.ext (show (s : ℝ) = 1 by linarith [s.property.2,t.property.1]),
      show t = 0 from Subtype.ext (show (t : ℝ) = 0 by linarith [s.property.2,t.property.1]),p.source,p.target]

def attaching {o : X} (p : Path o o) : C(Circle,X) :=
  once_quotient.lift p.toContinuousMap (once_factors p)

theorem attaching_once {o : X} (p : Path o o) : attaching p ∘ once = p :=
  funext fun t ↦ DFunLike.congr_fun (once_quotient.lift_comp p.toContinuousMap (once_factors p)) t

theorem once_generates (a : Pi1 Circle 1) : a = loopClass (integerLoop 1) ^ winding a := by
  apply winding_bijective.1
  have he : windingIso (loopClass (integerLoop 1)) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg Multiplicative.ofAdd (winding_integerLoop 1)
  unfold winding
  rw [map_zpow,he]
  simp

theorem trivial_on_boundary {o : X} (p : Path o o) (hw : FlatOn univ w)
    (h : w p = 1) :
    ∃ k : Circle → G, k 1 = 1 ∧ ∀ q : I → Circle,Continuous q →
      w (attaching p ∘ q) * k (q 1) = k (q 0) := by
  have ht := hw.pull (attaching p).continuous.continuousOn (S := univ) (fun _ _ ↦ trivial)
  apply primitive 1 ht
  intro q
  change ht.rep 1 (loopClass q) = 1
  rw [once_generates (loopClass q),map_zpow,ht.rep_loop]
  change (w (attaching p ∘ once)) ^ _ = 1
  rw [attaching_once,h,one_zpow]

end ANNS.AlgebraicTopology.Cell
