module

public import Oka.FibreExcision
public import Oka.OpenAtlas

/-! Support as the complement of the largest open on which a module sheaf vanishes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {U V W : Opens X} {p : X}



/-- Closed support. For a finite type sheaf it is exactly the nonzero stalk locus. -/
def moduleSupport (M : SheafOfModules.{0} R) : Set X :=
  {p | ¬ ∃ U : Opens X, p ∈ U ∧ ZeroOn M U}

theorem support_closed (M : SheafOfModules.{0} R) : IsClosed (moduleSupport M) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hu,h⟩ := not_not.mp hx
  exact mem_of_superset (U.isOpen.mem_nhds hu) (fun _ hy hz => hz ⟨U,hy,h⟩)

abbrev offSupport (M : SheafOfModules.{0} R) : Opens X :=
  ⟨(moduleSupport M)ᶜ,(support_closed M).isOpen_compl⟩

theorem ZeroOn.le_off (h : ZeroOn M U) : U ≤ offSupport M :=
  fun _ hx hz => hz ⟨U,hx,h⟩

theorem ZeroOn.mono (h : ZeroOn M U) (i : V ≤ U) : ZeroOn M V :=
  fun j s => h (j.trans i) s

theorem zero_off (M : SheafOfModules.{0} R) : ZeroOn M (offSupport M) := by
  intro U i s
  choose V hv hz using fun x : U => not_not.mp (show x.val ∉ moduleSupport M from i x.property)
  apply local_eq M (A := fun p => U ⊓ V p) (fun _ => inf_le_left)
    (fun p hp => ⟨⟨p,hp⟩,hp,hv _⟩)
  intro p
  rw [rst_zero]
  exact hz p inf_le_right _

theorem zeroOn_iff : ZeroOn M U ↔ U ≤ offSupport M :=
  ⟨ZeroOn.le_off,fun h => ZeroOn.mono (zero_off M) h⟩

theorem support_le {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
    {L : SheafOfModules.{0} S} (h : ZeroOn L (offSupport M)) : moduleSupport L ⊆ moduleSupport M :=
  fun _ hx => Classical.byContradiction fun hy => hx ⟨_,hy,h⟩

theorem support_restrict (M : SheafOfModules.{0} R) (U : Opens X) :
    moduleSupport (Open.restrict U M) ⊆ Subtype.val ⁻¹' moduleSupport M := by
  intro x hx
  by_contra hn
  apply hx
  refine ⟨Open.down U (offSupport M),hn,?_⟩
  intro V i s
  apply (Open.sec U M V).injective
  rw [map_zero]
  exact zero_off M ((Open.up_mono U i).trans (Open.cut U (offSupport M))) _

/-- The finite cover is only required on the part of the support over U. -/
def Carries (M : SheafOfModules.{0} R) (U V : Opens X) : Prop :=
  ∀ x ∈ U, x ∈ moduleSupport M → x ∈ V

theorem Carries.mono (h : Carries M U V) {T : Opens X} (i : T ≤ U) (j : V ≤ W) :
    Carries M T W := fun x hx hs => j (h x (i hx) hs)

theorem Carries.union (h : Carries M U V) :
    U ≤ (U ⊓ V) ⊔ (U ⊓ offSupport M) := by
  intro x hx
  by_cases hs : x ∈ moduleSupport M
  · exact Or.inl ⟨hx,h x hx hs⟩
  · exact Or.inr ⟨hx,hs⟩

end Oka.Grauert
