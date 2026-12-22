module

public import ANNS.ChapterIII.PoleGluing

/-! # ANNS V.4.6. A single global function with prescribed polar jets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
variable {P B}
variable {u : J → X → ℂ}
namespace Windows
variable (D : Windows P)

/-- A nonnegative function on the ambient space. Only its germ on the
punctured neighborhood of S matters. A finite list keeps the active
choice inside the initial patch near every point of S. -/
def modulusSq (t : J → J → X → ℂ) (m : ℕ) (u : J → X → ℂ) (x : X) : ℝ :=
  if h : ∃ b ∈ D.labels, D.alpha b x ≠ 0 then
    ‖D.sectionVal t m u (D.index h.choose) x‖ ^ 2
  else 0

theorem active (hx : D.total x ≠ 0) : ∃ b ∈ D.labels, D.alpha b x ≠ 0 := by
  by_contra! he
  exact zero_ne_one ((Finset.sum_eq_zero he).symm.trans (D.sum_one hx))

theorem formula (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m)
    (hi : z ∈ P.U i) (u : J → X → ℂ) :
    ∀ᶠ y in 𝓝 z.val, P.w i y ≠ 0 →
      D.modulusSq t m u y =
        ‖principal m (P.w i y) + D.correction (weight t m) (edge P t m) u i y‖ ^ 2 := by
  have h (b : S) : ∀ᶠ y in 𝓝 z.val, D.alpha b y ≠ 0 → P.w i y ≠ 0 →
      ‖D.sectionVal t m u i y‖ = ‖D.sectionVal t m u (D.index b) y‖ := by
    by_cases e : z ∈ P.U (D.index b)
    · exact (D.norm_agrees hm ht ho hi e u).mono fun _ h' _ => h'
    exact (D.near_zero e).mono fun _ h' hn => (hn h').elim
  filter_upwards [(eventually_all_finite D.labels.finite_toSet).mpr (fun b _ => h b),
    D.near_total z] with y hy hn hw
  have ha := D.active hn
  rw [modulusSq,dite_eq_left ha,← hy ha.choose ha.choose_spec.1 ha.choose_spec.2 hw]
  rfl

theorem formula_off (hm : 0 < m) (ht : P.Unitary t) (ho : P.Order t m)
    (hi : z ∈ P.U i) (u : J → X → ℂ) :
    ∀ᶠ y in 𝓝 z.val, y ∉ S →
      D.modulusSq t m u y =
        ‖principal m (P.w i y) + D.correction (weight t m) (edge P t m) u i y‖ ^ 2 := by
  have hx : z.val ∈ (P.frame i).domain := P.inside i hi
  filter_upwards [D.formula hm ht ho hi u,(P.frame i).domain.isOpen.eventually_mem hx]
    with y he hy hn
  apply he
  intro hz
  apply hn
  apply ((P.frame i).locus y hy).mpr
  funext l
  obtain rfl := Subsingleton.elim l (0 : Fin 1)
  exact hz

end Windows

end ANNS.ChapterIII.UedaLevi
