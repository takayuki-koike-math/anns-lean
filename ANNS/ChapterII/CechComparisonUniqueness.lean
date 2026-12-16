module

public import ANNS.ChapterII.CechCanonicalComparison

/-! # ANNS II.3.79. Independence of the choice of injectives from the boundary characterization -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

/-- Characterization at a fixed cover by degree zero and the connecting formula.
No naturality or compatibility with refinement is needed for uniqueness. -/
theorem kappa_unique (hu : iSup U = ⊤)
    (k : ∀ (F : AbSheaf X) (n : ℕ), Hc F U n →+ Hs F n)
    (h0 : ∀ F, k F 0 = (comparisonZero F hu).hom.hom)
    (hδ : ∀ {T : ShortComplex (AbSheaf X)} (h : T.ShortExact) [Injective T.X₂]
      (n : ℕ) (a : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0)
      (b : A T.X₂ U n) (hb : d T.X₂ U n b = cm U T.f (n+1) a),
      k T.X₁ (n+1) (cl a ha) =
        connectingS h n (k T.X₃ n (cl (cm U T.g n b) (shift_closed b a hb))))
    (F : AbSheaf X) (n : ℕ) : k F n = kappa F n hu := by
  induction n generalizing F with
  | zero => exact (h0 F).trans (kappa_zero F hu).symm
  | succ n ih =>
    ext z
    obtain ⟨a,ha,rfl⟩ := cl_surj z
    obtain ⟨b,hb⟩ := shift_down (row F) hu a ha
    have e := hδ (seq F) n a ha b hb
    rw [ih] at e
    exact e.trans (kappa_primitive (seq F) hu a ha b hb).symm

end Comparison

end OrderedCech

end ANNS.ChapterII
