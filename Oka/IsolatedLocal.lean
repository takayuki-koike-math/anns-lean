module

public import Oka.IsolatedFamily

/-! An isolated system of equations extends canonically to a locally finitely generated family on the entire base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} {U : Opens Y} {J : Ideal (stalk S p)}

theorem of_equations [T1Space Y] (b : Atlas B) (e : P p = J) (k : zeros P ⊆ {p})
    (W : Equations S p J) (w : W.closedAt D) : Local P := by
  subst J
  intro y
  by_cases hy : y = p
  · subst y
    exact ⟨W.U,W.mem,↥W.list.toFinset,inferInstance,_,defines W (TraceBase.fits b W w k)⟩
  let V : Opens Y := ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
  refine ⟨V,hy,Unit,inferInstance,fun _ => 1,?_⟩
  intro z hz
  have t : P z = ⊤ := by
    by_contra h
    exact hz (k (show z ∈ zeros P from h))
  rw [t]
  symm
  refine Ideal.eq_top_of_isUnit_mem _ (x := 1) ?_ isUnit_one
  unfold Nullstellensatz.generated
  exact Ideal.subset_span (Set.mem_range.mpr ⟨(),map_one _⟩)

theorem local_of_closed [T1Space Y] (b : Atlas B) (W : Equations S p J) (w : W.closedAt D) :
    Local (family p J) :=
  of_equations b (here p J) (subset p J) W w

theorem local_of_primary [T1Space Y] (b : Atlas B) (t : AtPoint D p J) :
    Local (family p J) :=
  local_of_closed b (primary D b p J t) (primary_closed D b p J t)
end Oka.Grauert.Isolated
