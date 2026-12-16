import ANNS.ChapterII.CechLerayComparison
import ANNS.ChapterII.CechGlobalCoefficients
import ANNS.ChapterII.CechGlobalBoundary

open CategoryTheory TopologicalSpace ANNS.ChapterII OrderedCech OrderedCech.Comparison
noncomputable section
attribute [local instance] has_ext
universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {T : ShortComplex (AbSheaf X)}

-- Only the kernel must be acyclic on the intersections for this identity.
example (h : T.ShortExact) (hF : Leray T.X₁ U)
    (n : ℕ) (z : Hc T.X₃ U n) :
    kappa T.X₁ (n+1) hF.1 (connecting h hF n z) =
      Sheaf.H.δ h n (n+1) rfl (kappa T.X₃ n hF.1 z) :=
  boundary_compare h hF n z

-- The Čech connecting homomorphism, transported through the two comparison maps.
example (h : T.ShortExact) (hF : Leray T.X₁ U) (hH : Leray T.X₃ U)
    (n : ℕ) (z : Hc T.X₃ U n) :
    (lerayIso hF (n+1)).hom (connecting h hF n z) =
      Sheaf.H.δ h n (n+1) rfl ((lerayIso hH n).hom z) :=
  boundary_compare h hF n z

example {F G : AbSheaf X} (f : F ⟶ G) (n : ℕ) (z : Global F n) :
    globalMap G n (globalCoeff f n z) = Sheaf.H.map f n (globalMap F n z) :=
  global_natural f n z

-- For the global boundary a single refinement supplies a lift and a cocycle.
example [T2Space X] [ParacompactSpace X] (h : T.ShortExact) (hu : iSup U = ⊤)
    {n : ℕ} (c : A T.X₃ U n) (hc : d T.X₃ U n c = 0) :
    ∃ (κ : Type u) (V : κ → Opens X) (hv : iSup V = ⊤) (a : A T.X₁ V (n+1))
      (ha : d T.X₁ V (n+1) a = 0),
      globalBoundary h n (leg T.X₃.obj n hu (cl c hc)) = leg T.X₁.obj (n+1) hv (cl a ha) := by
  obtain ⟨κ,V,hv,_,_,a,ha,_,_,e⟩ := globalBoundary_compute h hu c hc
  exact ⟨κ,V,hv,a,ha,e⟩
