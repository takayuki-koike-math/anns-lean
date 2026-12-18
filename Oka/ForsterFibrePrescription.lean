module

public import Oka.ForsterFibreMap
public import Oka.LerayConvexity
public import Oka.AnalyticRankLocus

/-! Prescribing arbitrary vectors in a closed discrete family of fibres of a coherent sheaf on a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]

abbrev fibreValue (s : Sec M ⊤) (x : X) := residue M x (JetInterpolation.atPoint X.scalars M x s)

theorem prescribe_fibres (H : IsStein X.A) (m : Coherent X.R M)
    (h : IsClosed E) (k : _root_.IsDiscrete E) (v : ∀ x : E, fibre M x.val) :
    ∃ s : Sec M ⊤, ∀ x : E, fibreValue s x = v x := by
  choose w t using fun x : E => (multiples X.T X.scalars M x.val).mkQ_surjective (v x)
  obtain ⟨s,l⟩ := JetInterpolation.jets X.T X.scalars X.atlas m H
    (Leray.isolated_of h k) (fun _ => 1) w
  refine ⟨s,fun x => ?_⟩
  have j : residue M x.val (JetInterpolation.atPoint X.scalars M x.val s - w x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (l x)
  rw [map_sub,sub_eq_zero] at j
  exact j.trans (t x)

theorem nonzero_fibres (H : IsStein X.A) (m : Coherent X.R M)
    (h : IsClosed E) (k : _root_.IsDiscrete E) (p : ∀ x ∈ E, 0 < number M x) :
    ∃ s : Sec M ⊤, ∀ x ∈ E, fibreValue s x ≠ 0 := by
  have u (x : E) : ∃ v : fibre M x.val, v ≠ 0 := by
    let _ := fibre_finite m x
    have : Nontrivial (fibre M x) := Module.finrank_pos_iff.mp (p x x.property)
    exact exists_ne _
  choose v t using u
  obtain ⟨s,w⟩ := prescribe_fibres H m h k v
  exact ⟨s,fun x hx => (w ⟨x,hx⟩).symm ▸ t ⟨x,hx⟩⟩

def rankLocus (M : SheafOfModules.{0} X.R) (j : ℕ) := {x : X | j ≤ number M x}

theorem rank_analytic (m : Coherent X.R M) (j : ℕ) :
    AnalyticSubset X.A (rankLocus M j) :=
  LocalRank.analytic X.T X.scalars M X.atlas (constants X) m j

theorem rank_mono (m : Coherent X.R M) (f : M ⟶ N) [Epi f] (j : ℕ) :
    rankLocus N j ⊆ rankLocus M j :=
  fun x hx => le_trans hx (number_le m f x)
end Oka.Grauert.Forster
