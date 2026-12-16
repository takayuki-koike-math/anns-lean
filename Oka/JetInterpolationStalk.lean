module

public import Oka.JetInterpolationSheaf
public import Oka.FormalLiftsObstruction

/-! The constrained subsheaf has exactly the specified stalks at an isolated set. Its quotient is supported there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (P : ∀ y, Part c M y) (d : Remmert.Isolated E) (e : ∀ y ∉ E, P y = ⊤)
variable (b : Atlas B) (hM : Coherent S M) (hP : Bounded D c P)

theorem into_condition (v : G c (constrained c P) p) :
    morph c p (inclusion c P) v ∈ P p := by
  obtain ⟨V,_,hv,t,rfl⟩ := ComplexStalk.repr v (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ]
  exact mem c P t hv

include d e

theorem near : ∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, y ≠ p → P y = ⊤ := by
  obtain ⟨V,i,h,hp⟩ := mem_nhds_iff.mp (d p)
  exact ⟨⟨V,h⟩,hp,fun y hy j => e y (fun t => j (i hy t))⟩

theorem from_condition (x : G c M p) (h : x ∈ P p) :
    ∃ t, morph c p (inclusion c P) t = x := by
  obtain ⟨U,hu,hv⟩ := near c P d e (p := p)
  obtain ⟨V,i,hp,t,rfl⟩ := ComplexStalk.repr x hu
  have ht (y : Y) (hy : y ∈ V) : ComplexStalk.germ c M hy t ∈ P y := by
    by_cases m : y = p
    · subst y
      exact h
    rw [hv y (i hy) m]
    let _ := structureAt c M y
    exact Submodule.mem_top
  exact ⟨ComplexStalk.germ c (constrained c P) hp (sectionOf c P t ht),by rw [morph_germ]; rfl⟩

abbrev result := cokernel (inclusion c P)
abbrev reduce : M ⟶ result c P := cokernel.π (inclusion c P)

theorem kernel_iff (x : G c M p) : morph c p (reduce c P) x = 0 ↔ x ∈ P p := by
  apply (ComplexStalk.exact c p (ShortComplex.exact_cokernel (inclusion c P)) x).trans
  exact ⟨by rintro ⟨v,rfl⟩; exact into_condition c P v,from_condition c P d e x⟩

theorem support : moduleSupport (result c P) ⊆ E := by
  intro y hy
  by_contra h
  obtain ⟨U,hu,i⟩ := near c P d e (p := y)
  apply hy
  refine ⟨U,hu,fun {V} j s => ?_⟩
  apply FormalLifts.vanishes c
  intro p hp
  obtain ⟨x,hx⟩ := ComplexStalk.onto c p (reduce c P) (ComplexStalk.germ c _ hp s)
  rw [← hx,kernel_iff c P d e]
  have t : P p = ⊤ := by
    by_cases g : p = y
    · subst p
      exact e y h
    exact i p (j hp) g
  rw [t]
  let _ := structureAt c M p
  exact Submodule.mem_top
end Oka.Grauert.JetInterpolation
