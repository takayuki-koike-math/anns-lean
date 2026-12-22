import ANNS.ChapterIII.LeviEquivalences

/- ANNS III.2.162 in the notation of III.1.41 and II.3.61. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII

variable {n : ℕ} {Ω : Opens (Fin n → ℂ)}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Set

example : Cartan.DomainConvex Ω ↔ Cartan.DomainOfHolomorphy Ω := Cartan.domain_iff_holomorphy
example : Cartan.DomainOfHolomorphy Ω ↔ SteinSpace (model Ω) := Cartan.holomorphy_iff_stein
example : Cartan.DomainOfHolomorphy Ω ↔ Cartan.WeakExhaustion Ω := Cartan.holomorphy_iff_weak

example (p : Cartan.DomainConvex Ω) {U : Set (Fin n → ℂ)}
    (o : IsOpen U) (c : IsConnected U) (b : (U ∩ frontier (Ω : Set (Fin n → ℂ))).Nonempty)
    (z : Fin n → ℂ) (i : z ∈ U ∩ (Ω : Set (Fin n → ℂ))) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ f Ω ∧
      ¬∃ g : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ g U ∧
        EqOn g f (connectedComponentIn (U ∩ (Ω : Set (Fin n → ℂ))) z) :=
  p.holomorphy U o c b z i

variable (p : Cartan.DomainOfHolomorphy Ω) (h : Coherent M)
include p h

example (x : Ω) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤), Submodule.span (ringAt (holomorphicSheaf Ω) x)
      (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  (Cartan.domain_of_holomorphy p h).1 x

example (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of Ω) (holomorphicSheaf Ω) ⊤ q).obj M) :=
  (Cartan.domain_of_holomorphy p h).2 q e

end

/- ANNS III.2.162 in the notation of III.1.41 and II.3.61. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII

variable {n : ℕ} {Ω : Opens (Fin n → ℂ)}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Plurisubharmonic
open scoped ContDiff

example : Cartan.ContinuousExhaustion Ω ↔ SteinSpace (model Ω) := Cartan.continuous_iff_stein

example : Cartan.DomainOfHolomorphy Ω ↔ Cartan.ContinuousExhaustion Ω := Cartan.holomorphy_iff_continuous

example : Cartan.DomainConvex Ω ↔ Cartan.ContinuousExhaustion Ω := Cartan.domain_iff_continuous

variable (v : (Fin n → ℂ) → ℝ) (k : ContinuousOn v Ω)
variable (b : Psh Ω (Plane.ofReal v)) (e : Exhaustion.Exhausts (fun x : Ω => v x.val))
include k b e

example : Cartan.DomainConvex Ω := Cartan.domain_iff_continuous.mpr ⟨v,k,b,e⟩

example : ∃ g : (Fin n → ℂ) → ℝ, ContDiffOn ℝ ∞ g Ω ∧ Strict.StrictOn Ω (Plane.ofReal g) ∧
    ∀ x ∈ Ω, v x ≤ g x := by
  obtain ⟨g,q,h⟩ := Cartan.Smoothing.Data.majorant (Ω := Ω) (v := v) ⟨k,b,e⟩
  exact ⟨g,q.smooth,q.strict,h⟩

variable (h : Coherent M)
include h

example (x : Ω) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤), Submodule.span (ringAt (holomorphicSheaf Ω) x)
      (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  (Cartan.domain_of_continuous ⟨v,k,b,e⟩ h).1 x

example (q : ℕ) (i : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of Ω) (holomorphicSheaf Ω) ⊤ q).obj M) :=
  (Cartan.domain_of_continuous ⟨v,k,b,e⟩ h).2 q i

example : Cartan.CompactGeneration M := Cartan.domain_compact_of_continuous ⟨v,k,b,e⟩ h

end

/- ANNS III.2.162 in the notation of III.1.41 and II.3.61. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII

variable {n : ℕ} {Ω : Opens (Fin n → ℂ)}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Cartan Cartan.Boundary ANNS.ChapterIII.Plurisubharmonic Set

example : DomainConvex Ω ↔ LocallyPseudoconvex Ω := domain_iff_local
example : DomainConvex Ω ↔ Psh Ω (Plane.ofReal (barrier Ω)) := domain_iff_log_distance
example : DomainConvex Ω ↔ NoContact Ω := domain_iff_no_contact

example (h : ∀ p ∈ frontier (Ω : Set (Fin n → ℂ)), ∃ V : Opens (Fin n → ℂ),
    p ∈ V ∧ DomainOfHolomorphy (Ω ⊓ V)) : DomainOfHolomorphy Ω := by
  apply DomainConvex.holomorphy
  apply domain_iff_local.mpr
  intro p hp
  obtain ⟨V,i,k⟩ := h p hp
  exact ⟨V,i,k.convex⟩

example {V : Opens (Fin n → ℂ)} (h : DomainConvex Ω) (k : DomainConvex V) :
    DomainConvex (Ω ⊓ V) := h.inter k

variable (p : Cartan.LocallyPseudoconvex Ω) (h : Coherent M)
include p h

example (x : Ω) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤), Submodule.span (ringAt (holomorphicSheaf Ω) x)
      (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  (Cartan.domain_of_local p h).1 x

example (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of Ω) (holomorphicSheaf Ω) ⊤ q).obj M) :=
  (Cartan.domain_of_local p h).2 q e

end

/- ANNS III.2.162 in the notation of III.1.41 and II.3.61. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.Coherence ANNS.ChapterII

variable {n : ℕ} {Ω : Opens (Fin n → ℂ)}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Cartan Cartan.Boundary ANNS.ChapterIII.Hypersurface Set Filter
open scoped Topology ComplexOrder

example (r : RegularBoundary Ω) : DomainOfHolomorphy Ω ↔ LeviPseudoconvex Ω :=
  holomorphy_iff_levi r
example (r : RegularBoundary Ω) : DomainConvex Ω ↔ LeviPseudoconvex Ω :=
  domain_iff_levi r
example (r : RegularBoundary Ω) : WeakExhaustion Ω ↔ LeviPseudoconvex Ω :=
  weak_iff_levi r
example (r : RegularBoundary Ω) : StrictExhaustion Ω ↔ LeviPseudoconvex Ω :=
  strict_iff_levi r
example (r : RegularBoundary Ω) : LocallyPseudoconvex Ω ↔ LeviPseudoconvex Ω :=
  local_iff_levi r

example (t : ∀ x ∈ frontier (Ω : Set (Fin n → ℂ)), ∃ ρ : (Fin n → ℂ) → ℝ,
    Defining.Defines (frontier (Ω : Set (Fin n → ℂ))) ⊤ ρ x ∧
      (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) ∧ ∀ u ∈ tangent ρ x, 0 ≤ form ρ x u u) :
    DomainOfHolomorphy Ω := (levi_of_smooth t).holomorphy

variable (p : Cartan.Boundary.LeviPseudoconvex Ω) (h : Coherent M)
include p h

example (x : Ω) :
    ∃ (k : ℕ) (s : Fin k → Sec M ⊤), Submodule.span (ringAt (holomorphicSheaf Ω) x)
      (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤ :=
  (Cartan.domain_of_levi p h).1 x

example (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of Ω) (holomorphicSheaf Ω) ⊤ q).obj M) :=
  (Cartan.domain_of_levi p h).2 q e

end
