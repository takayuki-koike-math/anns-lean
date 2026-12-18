module

public import Oka.AnalyticSpaceTestEquations

/-! Every ideal containing a power of the maximal ideal is realized as a closed ideal supported at that point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {W X Y Z : AnalyticSpace}

open IdealFamily
variable {x : X} (J : Ideal (X.LocalRing x))

def family : Ideals X.R := fun y => if h : y = x then h.symm ▸ J else ⊤
theorem at_center : family J x = J := by simp [family]
theorem off_center {y : X} (h : y ≠ x) : family J y = ⊤ := dite_eq_right h

theorem power_off {y : X} (h : y ≠ x) (n : ℕ) :
    power X.T (pointIdeal x).ideal n y = ⊤ := by
  change (pointIdeal x).ideal y ^ n = ⊤
  rw [pointIdeal_away h,← Ideal.one_eq_top,one_pow]

variable {n : ℕ} (l : maximal X.T x ^ n ≤ J)

include l in
theorem finite : Local (family J) := by
  have f := Local.pow X.T (pointIdeal x).finite n
  intro p
  obtain ⟨D,hp,I,fI,a,ha⟩ := f p
  by_cases e : p = x
  · subst p
    obtain ⟨U,u,h,m,s,r⟩ := generators J hp
    let b := fun i => ρ X.R u (a i)
    have k : Defines (power X.T (pointIdeal x).ideal n) b := ha.restrict u
    refine ⟨U,h,I ⊕ Fin m,inferInstance,Sum.elim b s,fun y hy => ?_⟩
    rw [join b s hy,← k y hy]
    by_cases g : y = x
    · subst y
      rw [r,at_center]
      change J = (pointIdeal x).ideal x ^ n ⊔ J
      rw [pointIdeal_here,sup_eq_right.mpr l]
    rw [off_center J g,power_off g,top_sup_eq]
  let U : Opens X := D ⊓ ⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩
  have u : U ≤ D := inf_le_left
  refine ⟨U,⟨hp,e⟩,I,fI,fun i => ρ X.R u (a i),fun y hy => ?_⟩
  rw [← (ha.restrict u) y hy]
  have t : y ≠ x := hy.2
  rw [off_center J t,power_off t]

def supported (l : maximal X.T x ^ n ≤ J) : ClosedIdeal X := ⟨family J,finite J l⟩

theorem locus (l : maximal X.T x ^ n ≤ J) (h : J ≠ ⊤) :
    (supported J l).locus = {x} := by
  ext y
  change family J y ≠ ⊤ ↔ y = x
  exact ⟨fun k => Classical.byContradiction fun e => k (off_center J e),fun e => by rw [e,at_center]; exact h⟩
end Infinitesimal
end Oka.Grauert.AnalyticSpace
