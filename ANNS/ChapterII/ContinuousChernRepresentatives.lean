module

public import ANNS.ChapterII.ContinuousChernClass

/-! # ANNS II.3.86. Equality, tensor quotients and existence of integral representatives -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace ExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {n : ℕ}

open ANNS.LineClass Transition OrderedCech.TopologicalComparison

variable [T2Space X] [ParacompactSpace X]

theorem firstChern_eq_iff (hu : iSup U = ⊤) (g k : A (units X) U 1)
    (hg : d (units X) U 1 g = 0) (hk : d (units X) U 1 k = 0) :
    firstChern hu g hg = firstChern hu k hk ↔
      ∃ f : A (units X) U 0, d (units X) U 0 f = g - k := by
  have he : firstChern hu g hg = firstChern hu k hk ↔ cl g hg = cl k hk := by
    unfold firstChern
    rw [(example_3_86 X).injective.eq_iff]
    constructor
    · intro h
      apply degree_one_inj (units X) hu
      rw [← global_apply,← global_apply,h]
    · intro h
      rw [h]
  rw [he,← sub_eq_zero,← cl_sub]
  exact cl_zero_iff _ _

theorem firstChern_sub (hu : iSup U = ⊤) (g k : A (units X) U 1)
    (hg : d (units X) U 1 g = 0) (hk : d (units X) U 1 k = 0) :
    firstChern hu (g-k) (by rw [map_sub,hg,hk,sub_self]) =
      firstChern hu g hg - firstChern hu k hk := by
  unfold firstChern
  rw [cl_sub,map_sub,map_sub]

theorem firstChern_log_refine (hu : iSup U = ⊤) (g : A (units X) U 1)
    (hg : d (units X) U 1 g = 0) :
    ∃ (κ : Type) (V : κ → Opens X) (hv : iSup V = ⊤) (r : Refinement U V)
      (f : A (scalars X) V 1) (a : A (GX X ℤ) V 2) (ha : d (GX X ℤ) V 2 a = 0),
      cm V (exponential X) 1 f = pull (units X).obj r 1 g ∧
      cm V (incl X) 2 a = d (scalars X) V 1 f ∧
      kappa (GX X ℤ) 2 hv (cl a ha) = firstChern hu g hg := by
  have := exp_epi X
  obtain ⟨κ,V,hv,r,f,hf⟩ := refine_lift (exponential X) hu g
  obtain ⟨a,ha,he,hw⟩ := firstChern_log hv (pull (units X).obj r 1 g)
    (by rw [d_pull r g,hg,map_zero]) f hf
  exact ⟨κ,V,hv,r,f,a,ha,hf,he,hw.trans (firstChern_refine hu hv r g hg)⟩

theorem firstChern_surj (z : Hs (GX X ℤ) 2) :
    ∃ (D : Cover X) (g : A (units X) D.family 1) (hg : d (units X) D.family 1 g = 0),
      firstChern D.total g hg = z := by
  obtain ⟨w,rfl⟩ := (example_3_86 X).surjective z
  obtain ⟨D,y,rfl⟩ := global_rep (units X) 1 w
  obtain ⟨g,hg,rfl⟩ := cl_surj y
  exact ⟨D,g,hg,rfl⟩

end ExponentialSequence

end ANNS.ChapterII
