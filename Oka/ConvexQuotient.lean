module

public import Oka.ConvexApproximation

/-! The quotient by global holomorphic functions. Compact hulls ensure that the quotient map is proper. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

def relation (A : Functions X) : Setoid X where
  r := Same A
  iseqv := ⟨fun _ _ => rfl,fun h s => (h s).symm,fun h k s => (h s).trans (k s)⟩

abbrev Space (A : Functions X) := Quotient (relation A)

def point (A : Functions X) (x : X) : Space A := Quotient.mk (relation A) x

theorem quotient (A : Functions X) : Topology.IsQuotientMap (point A) :=
  isQuotientMap_quotient_mk' (s := relation A)

def π (A : Functions X) : TopCat.of X ⟶ TopCat.of (Space A) :=
  TopCat.ofHom ⟨point A,(quotient A).continuous⟩

theorem same (A : Functions X) (x y : X) : point A x = point A y ↔ Same A x y := Quotient.eq

def values (A : Functions X) : Space A → A.Global → ℂ :=
  Quotient.lift (fun x s => A.val s x) (fun _ _ h => funext h)

theorem values_injective (A : Functions X) : Function.Injective (values A) := by
  intro x y
  obtain ⟨u,rfl⟩ := (quotient A).surjective x
  obtain ⟨v,rfl⟩ := (quotient A).surjective y
  exact fun e => (same _ _ _).mpr (fun s => congrFun e s)

theorem values_continuous (A : Functions X) : Continuous (values A) :=
  (quotient A).continuous_iff.mpr (continuous_pi (fun s => A.continuous s))

instance spaceT2 (A : Functions X) : T2Space (Space A) :=
  t2_iff_isClosed_diagonal.mpr (by
    have e : diagonal (Space A) = {z : Space A × Space A | values A z.1 = values A z.2} :=
      Set.ext fun _ => (values_injective A).eq_iff.symm
    rw [e]
    exact isClosed_eq ((values_continuous A).comp continuous_fst)
      ((values_continuous A).comp continuous_snd))

variable [LocallyCompactSpace X] (H : Convex A)
include H

theorem closed : IsClosedMap (point A) := by
  intro F hF
  apply (quotient A).isCoinducing.isClosed_preimage.mp
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨K,hK,hxK⟩ := exists_compact_mem_nhds x
  have hc := ((H K hK).inter_right hF).image (quotient A).continuous
  have h : point A x ∈ point A '' (A.hull K ∩ F) := by
    by_contra hn
    obtain ⟨y,⟨hy,hy'⟩,z,hz,e⟩ := mem_closure_iff_nhds.mp hx _
      (inter_mem hxK ((quotient A).continuous.continuousAt (hc.isClosed.isOpen_compl.mem_nhds hn)))
    exact hy' ⟨z,⟨((same _ _ _).mp e.symm).hull hy,hz⟩,e⟩
  exact image_mono inter_subset_right h

omit [LocallyCompactSpace X] in
theorem fibre_compact (z : Space A) : IsCompact (Fiber (π A) z) := by
  obtain ⟨x,rfl⟩ := (quotient A).surjective z
  exact (H {x} isCompact_singleton).of_isClosed_subset
    (isClosed_singleton.preimage (quotient A).continuous)
    (fun y hy => ((same A x y).mp (Eq.symm hy)).hull rfl)

theorem proper : IsProperMap (π A) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨(quotient A).continuous,closed H,fibre_compact H⟩
end Oka.Grauert.Convexity
