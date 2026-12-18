module

public import Oka.ClosedQuotientKernel
public import Oka.IdealFamilyLocal

/-! Images of generators of the ambient vanishing ideal generate the reduction kernel, locally and after arbitrary restrictions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (l : ∀ p : E, F p.val ≤ maximal D p.val)

theorem generate [Fintype I] {s : I → Coeff S U}
    (k : Defines (Components.along D E) s)
    (i : P ≤ Restriction.cut E U) (a : Coeff (sheaf D F E) P)
    (ha : ringPart (reduction D F l) P a = 0) (hp : p ∈ P) :
    ∃ (Q : Opens E) (j : Q ≤ P), p ∈ Q ∧ ∃ c : I → Coeff (sheaf D F E) Q,
      (∑ t, c t * ρ (sheaf D F E) (j.trans i) (project D F E U (s t))) =
        ρ (sheaf D F E) j a := by
  obtain ⟨V,hv,r,j,v,e,z⟩ := lift_kernel D F l a hp (show p.val ∈ U from i hp) ha
  have t : germ S hv v ∈ Components.along D E p.val := ⟨V,hv,v,z,rfl⟩
  rw [k.restrict r p.val hv] at t
  obtain ⟨W,d,hw,c,y⟩ := (Nullstellensatz.combination hv _ _).mp t
  have m := cut_le E d
  refine ⟨Restriction.cut E W,m.trans j,hw,fun t => project D F E W (c t),?_⟩
  rw [← Transfer.rr m j,e,← project_res D F E d,y,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_mul,Transfer.rr,project_res]

theorem finite (g : Local (Components.along D E)) (p : E) :
    ∃ (P : Opens E), p ∈ P ∧
      ∃ (I : Type) (_ : Fintype I) (s : I → Coeff (sheaf D F E) P),
      (∀ t, ringPart (reduction D F l) P (s t) = 0) ∧
      ∀ {Q : Opens E} (i : Q ≤ P) (a : Coeff (sheaf D F E) Q),
        ringPart (reduction D F l) Q a = 0 →
        ∀ x ∈ Q, ∃ (L : Opens E) (j : L ≤ Q), x ∈ L ∧
          ∃ c : I → Coeff (sheaf D F E) L,
            (∑ t, c t * ρ (sheaf D F E) (j.trans i) (s t)) = ρ (sheaf D F E) j a := by
  obtain ⟨U,hp,I,fI,s,k⟩ := g p.val
  exact ⟨Restriction.cut E U,hp,I,fI,fun t => project D F E U (s t),
    fun t => (project_vanishes_iff D F l _).mpr fun _ hy => k.mem hy t,
    fun i a ha _ hx => generate D F l k i a ha hx⟩
end Oka.Grauert.ClosedQuotient
