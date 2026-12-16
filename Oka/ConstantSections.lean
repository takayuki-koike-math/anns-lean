module

public import Oka.PointCoherence

/-! Finiteness over the subring of complex constants on each open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R}


def constants (B : Functions Y) (U : Opens Y) : Subring (Coeff B.R U) where
  carrier := {s | ∃ z : ℂ, ∀ y : U, B.ev y s = z}
  one_mem' := ⟨1,fun _ => map_one _⟩
  zero_mem' := ⟨0,fun _ => map_zero _⟩
  add_mem' := by
    rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun y => by rw [map_add,ha,hb]⟩
  neg_mem' := by
    rintro s ⟨a,ha⟩
    exact ⟨-a,fun y => by rw [map_neg,ha]⟩
  mul_mem' := by
    rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun y => by rw [map_mul,ha,hb]⟩

theorem constants_noetherian (b : B.Calculus) (p : U) :
    IsNoetherianRing (constants B U) := by
  let e := (B.ev p).comp (constants B U).subtype
  have hi : Function.Injective e := by
    rintro ⟨x,a,ha⟩ ⟨y,c,hc⟩ h
    change B.ev p x = B.ev p y at h
    rw [ha,hc] at h
    exact Subtype.ext (B.ext fun u => by rw [ha,hc,h])
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨s,h⟩ := b (I := Empty) Empty.elim U (fun _ => z) (fun _ _ => analyticAt_const)
    exact ⟨⟨s,z,h⟩,h p⟩
  let i := RingEquiv.ofBijective e ⟨hi,hs⟩
  exact isNoetherianRing_of_surjective ℂ _ i.symm.toRingHom i.symm.surjective

theorem const_span {s : Set (Sec N U)} {z : Sec N U}
    (h : z ∈ Submodule.span (constants B U) s) :
    z ∈ Submodule.span (Coeff B.R U) s := by
  induction h using Submodule.span_induction with
  | mem _ hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul r _ _ h => exact Submodule.smul_mem _ r.val h

theorem const_cut {s : Set (Sec N U)} {z : Sec N U}
    (h : z ∈ Submodule.span (constants B U) s) (i : V ≤ U) :
    rst N i z ∈ Submodule.span (constants B V) (rst N i '' s) := by
  induction h using Submodule.span_induction with
  | mem _ hx => exact Submodule.subset_span (mem_image_of_mem _ hx)
  | zero => rw [rst_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [rst_add]; exact Submodule.add_mem _ h k
  | smul r x _ h =>
    obtain ⟨a,ha⟩ := r.property
    change rst N i (r.val • x) ∈ _
    rw [rst_smul]
    exact Submodule.smul_mem _ (⟨ρ B.R i r.val,a,fun p => (B.res _ _ _).trans (ha _)⟩ :
      constants B V) h

def FiniteConstants (N : SheafOfModules.{0} B.R) : Prop :=
  ∃ s : Set (Sec N ⊤), s.Finite ∧ ∀ (V : Opens Y) (w : Sec N V),
    w ∈ Submodule.span (constants B V) (rst N le_top '' s)


theorem FiniteConstants.finite (h : FiniteConstants (B := B) N) : N.IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨s,hs,he⟩ := h
  let _ := hs.fintype
  refine ⟨⊤,trivial,s,inferInstance,Subtype.val,?_⟩
  intro W i x q hq
  refine ⟨W,le_rfl,hq,?_⟩
  rw [rst_id,spanAt]
  have eq : range (fun j : s => rst N i j.val) = rst N i '' s := by
    ext y
    exact ⟨by rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩,
      by rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩⟩
  rw [eq]
  exact const_span (he _ _)

theorem finiteConstants_on (U : Opens Y) {s : Set (Sec N ⊤)} (hs : s.Finite)
    (he : ∀ (V : Opens Y), V ≤ U → ∀ w : Sec N V,
      w ∈ Submodule.span (constants B V) (rst N le_top '' s)) :
    FiniteConstants (B := onOpen B U) (Open.restrict U N) := by
  let g := fun t : Sec N ⊤ => (Open.sec U N ⊤).symm (rst N le_top t)
  refine ⟨g '' s,hs.image _,?_⟩
  intro W w
  change Sec N (Open.up U W) at w
  let P := Submodule.span (constants (onOpen B U) W)
    (rst (Open.restrict U N) (le_top (a := W)) '' (g '' s))
  change w ∈ P
  have hw := he (Open.up U W) (Open.up_le U) w
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨t,ht,rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨g t,mem_image_of_mem _ ht,?_⟩
    exact rst_rst N (Open.up_mono U (le_top (a := W))) le_top t
  | zero => exact P.zero_mem
  | add _ _ _ _ h k => exact P.add_mem h k
  | smul r x _ h =>
    obtain ⟨z,hz⟩ := r.property
    exact P.smul_mem (⟨r.val,z,fun _ => hz _⟩ : constants (onOpen B U) W) h

theorem FiniteConstants.restrict (h : FiniteConstants (B := B) N) (U : Opens Y) :
    FiniteConstants (B := onOpen B U) (Open.restrict U N) := by
  obtain ⟨s,hs,he⟩ := h
  exact finiteConstants_on U hs (fun V _ => he V)

theorem FiniteConstants.noetherian (h : FiniteConstants (B := B) N) (b : B.Calculus)
    (p : U) : IsNoetherian (constants B U) (Sec N U) := by
  obtain ⟨s,hs,he⟩ := h
  let _ := constants_noetherian b p
  have fg : (⊤ : Submodule (constants B U) (Sec N U)).FG := by
    rw [Submodule.fg_def]
    exact ⟨_,hs.image (rst N (le_top (a := U))),top_unique (fun v _ => he U v)⟩
  let _ := isNoetherian_of_fg_of_noetherian _ fg
  exact isNoetherian_of_linearEquiv Submodule.topEquiv

end Oka.Grauert
