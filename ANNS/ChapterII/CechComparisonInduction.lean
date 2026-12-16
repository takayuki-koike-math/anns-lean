module

public import ANNS.ChapterII.CechComparisonStep

/-! # ANNS II.3.79(i). Induction, compatibility with all exact triples and naturality -/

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
set_option maxHeartbeats 135000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

variable {T : ShortComplex (AbSheaf X)}

def successor (s : Stage X n) : Stage X (n+1) where
  k F ι U hu := by
    let v := stepHom (U := U) (T := row F) s (seq F) hu
    exact v
  natural {F G} _ _ f hu z := by
    obtain ⟨φ,e⟩ := extend (seq F) (row G) f
    have w := step_natural (T := row F) (R := row G) s (seq F) hu (seq G) φ z
    rw [e] at w
    exact w
  refine {F} _ _ _ _ r hu hv z := step_refine (T := row F) s (seq F) hu r hv z

def stage (X : TopCat.{u}) : (n : ℕ) → Stage X n
  | 0 => base X
  | n+1 => successor (stage X n)

abbrev kappa (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤) : Hc F U n →+ Hs F n :=
  (stage X n).k F hu

theorem kappa_natural (f : F ⟶ G) (hu : iSup U = ⊤) (z : Hc F U n) :
    kappa G n hu (hm U f n z) = Sheaf.H.map f n (kappa F n hu z) :=
  (stage X n).natural f hu z

theorem kappa_refine (r : Refinement U V) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (z : Hc F U n) :
    kappa F n hv (onH F.obj r n z) = kappa F n hu z :=
  (stage X n).refine r hu hv z

theorem kappa_zero (F : AbSheaf X) (hu : iSup U = ⊤) :
    kappa F 0 hu = (comparisonZero F hu).hom.hom := rfl

theorem kappa_primitive (h : T.ShortExact) (hu : iSup U = ⊤)
    (a : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0)
    (b : A T.X₂ U n) (hb : d T.X₂ U n b = cm U T.f (n+1) a) :
    kappa T.X₁ (n+1) hu (cl a ha) =
      connectingS h n (kappa T.X₃ n hu (cl (cm U T.g n b) (shift_closed b a hb))) := by
  obtain ⟨φ,e⟩ := extend h (row T.X₁) (𝟙 T.X₁)
  have he : d (row T.X₁).X₂ U n (cm U φ.τ₂ n b) = cm U (row T.X₁).f (n+1) a := by
    rw [d_cm,hb,cm_comp,← φ.comm₁₂,e,Category.id_comp]
  have w := value_natural (stage X n) h hu (seq T.X₁) φ b (shift_closed b a hb)
  rw [e,map_id] at w
  exact (step_spec (stage X n) (seq T.X₁) hu a ha (cm U φ.τ₂ n b) he).trans w

end Comparison

end OrderedCech

end ANNS.ChapterII
