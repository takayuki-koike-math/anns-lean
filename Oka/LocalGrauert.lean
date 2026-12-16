module

public import Oka.OpenAtlas
public import Oka.TopImage
public import Oka.NormalCriterion

/-! Finiteness above locally isolated subsets of the base, and the local form of the relative estimates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Stein Stein.Open


theorem coherent_of_basis
    (h : ∀ p : Y, ∀ U : Opens Y, p ∈ U →
      ∃ V : Opens Y, V ≤ U ∧ p ∈ V ∧ Coherent (ring V R) (restrict V M)) : Coherent R M := by
  constructor
  · apply Thickening.finite_of
    intro p
    obtain ⟨V,_,hp,h⟩ := h p ⊤ trivial
    let x : V := ⟨p,hp⟩
    obtain ⟨D,hd,I,fi,s,hs⟩ := SiteSections.getSections _ h.1 x
    refine ⟨up V D,(up_mem V x).mpr hd,I,fi,fun k => sec V M D (s k),?_⟩
    intro W i t q hq
    let y : V := ⟨q,up_le V (i hq)⟩
    let u := (sec V M (down V W)).symm (rst M (Open.cut V W) t)
    obtain ⟨T,k,j,ht,b,he⟩ := hs (down V W) (lift V i) u y hq
    refine ⟨up V T,(up_mono V k).trans (Open.cut V W),(up_mem V y).mpr ht,?_⟩
    rw [Thickening.spanAt]
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨b,?_⟩
    have hw := congrArg (sec V M T) he
    rw [map_sum] at hw
    exact hw.trans (rst_rst M (up_mono V k) (Open.cut V W) t)
  · intro D n φ
    apply kernel_of_solved
    intro p hp
    obtain ⟨V,i,hv,e⟩ := h _ _ hp
    exact solved_from_open i hv e _
end

open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Locality
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y]
variable (g : Map A B f) (sm : Smooth A) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)

include sm a b hf hM in
theorem proper_isolated (h : ∀ p : Y, ∃ U : Opens Y, p ∈ U ∧
    ZeroOn M (pre f (U ⊓ ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩)))
    (q : ℕ) : Coherent B.R (imageModule g q M) := by
  apply coherent_of_basis
  intro p D hp
  obtain ⟨V,hv,he⟩ := h p
  obtain ⟨U,i,hu,hs⟩ := b p (D ⊓ V) ⟨hp,hv⟩
  refine ⟨U,i.trans inf_le_left,hu,?_⟩
  let y : U := ⟨p,hu⟩
  let _ := (pre f U).isOpen.locallyCompactSpace
  apply coherent_via_iso (open_base_change g.ringMap U M q)
  apply proper_over_finite_set (sub_map g U) (sub_smooth sm _) (sub_atlas a _)
    (sub_atlas b _) (IsStein.calculus hs) (sub_proper hf U) (Open.coherent _ hM)
    (finite_singleton y) _ q
  intro W j t
  apply he (V := up (pre f U) W) _ t
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(i x.property).2,fun e => j hx (show part f U x = y from Subtype.ext e)⟩

include sm a b hf hM in
theorem proper_discrete [DiscreteTopology Y] (q : ℕ) :
    Coherent B.R (imageModule g q M) := by
  apply proper_isolated g sm a b hf hM _ q
  intro p
  refine ⟨⟨{p},isOpen_discrete _⟩,rfl,?_⟩
  intro W i x
  exact empty_eq M (fun _ hw => (i hw).2 (i hw).1) _ _

include sm a b hf hM in
theorem near_parameter (hs : SteinOpen B U) (s : (onOpen B U).Global)
    (hz : {y | (onOpen B U).val s y = 0}.Finite) (q k : ℕ) :
    Coherent (ring U B.R) (Cuts.quotient (restrict U (imageModule g q M)) (s^k)) ∧
    Coherent (ring U B.R) (Cuts.torsion (restrict U (imageModule g q M)) (s^k)) := by
  let _ := (pre f U).isOpen.locallyCompactSpace
  have e := open_base_change g.ringMap U M q
  have h := proper_parameter (sub_map g U) (sub_smooth sm _) (sub_atlas a _)
    (sub_atlas b _) (IsStein.calculus hs) (sub_proper hf U) (Open.coherent _ hM)
    s hz q k
  exact ⟨coherent_via_iso (cokernel.mapIso _ _ e e (Cuts.natural (s^k) e.hom)) h.1,
    coherent_via_iso (kernel.mapIso _ _ e e (Cuts.natural (s^k) e.hom)) h.2⟩

end Oka.Grauert
