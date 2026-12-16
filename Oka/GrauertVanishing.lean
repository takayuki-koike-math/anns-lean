module

public import Oka.GrauertProperCover
public import Oka.GrauertDerived

/-! Local cohomological dimension of a proper holomorphic map. A single bound
near the chosen point works for all coherent modules, with no fibre dimension
or embedding dimension bound. -/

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
open Stein


def ZeroOn (M : SheafOfModules.{0} R) (U : Opens Y) : Prop :=
  ∀ {V : Opens Y}, V ≤ U → ∀ t : Sec M V, t = 0

theorem ZeroOn.iso (e : N ≅ M) (h : ZeroOn M U) : ZeroOn N U := by
  intro V i s
  have he : action e.inv V (action e.hom V s) = s := by
    rw [action_comp,Iso.hom_inv_id]
    rfl
  rw [← he,h i (action e.hom V s),map_zero]

theorem ZeroOn.isZero (h : ZeroOn M U) : IsZero (Open.restrict U M) := by
  rw [IsZero.iff_id_eq_zero]
  ext V s
  exact h (Open.up_le U (Y := V.unop)) s

theorem ZeroOn.global (h : ∀ p : Y, ∃ U : Opens Y, p ∈ U ∧ ZeroOn M U) : IsZero M := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext V s
  change s = (0 : Sec M V.unop)
  choose W hw hz using h
  apply local_eq M (A := fun p => V.unop ⊓ W p) (fun _ => inf_le_left)
    (fun p hp => ⟨p,hp,hw p⟩)
  intro p
  rw [rst_zero]
  exact hz p inf_le_right _

theorem Model.zero {A B D : SheafOfModules.{0} R} {b : A ⟶ B} {d : B ⟶ D}
    (H : Model b d M U)
    (h : ∀ {V : Opens Y}, V ≤ U → ∀ x, action d V x = 0 → lifts b x) :
    ZeroOn M U := by
  intro V i s
  choose W j hw x hx e using fun p : V => H.onto i s p p.property
  apply local_eq M j (fun p hp => ⟨⟨p,hp⟩,hw ⟨p,hp⟩⟩)
  intro p
  rw [rst_zero,← e p]
  exact (H.exact _ _ _).mpr (h ((j p).trans i) _ (hx p))

end

section
open AnalyticSheaf Transfer SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M N : SheafOfModules.{0} R}

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

/-- Acyclicity on a neighbourhood basis is sufficient. -/
theorem derived_zeroOn {n : ℕ} (h : ∀ {W : Opens Y}, W ≤ U → ∀ x ∈ W,
    ∃ V : Opens Y, V ≤ W ∧ x ∈ V ∧
      Resolution.ExactOn (injectiveResolution M) (pre f V) n) :
    ZeroOn (((direct σ).rightDerived (n+1)).obj M) U := by
  let K := derivedComplex σ M
  apply ZeroOn.iso (((injectiveResolution M).isoRightDerivedObj (direct σ) (n+1)) ≪≫
    compareHomology K (n+1))
  apply (classModel K (n+1) U).zero
  intro W i s hs p hp
  obtain ⟨V,j,hv,he⟩ := h i p hp
  have h' : action ((ofComplex K).d (n+2)) V (rst _ j s) = 0 := by
    rw [action_res,hs,rst_zero]
  obtain ⟨z,hz⟩ := he (upstairs σ _ V (rst _ j s)) h'
  exact ⟨V,j,hv,(upstairs σ _ V).symm z,hz⟩

end

open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (g : Map A B f) (b : Atlas B)
include b

theorem PairCover.zeroOn (C : PairCover A f p)
    {M : SheafOfModules.{0} A.R} (hM : Coherent A.R M)
    {q : ℕ} (hq : 0 < q) (hn : C.s.card ≤ q) :
    ZeroOn (((direct g.ringMap).rightDerived q).obj M) C.base := by
  cases q with
  | zero => omega
  | succ n =>
    apply derived_zeroOn
    intro W i x hx
    obtain ⟨V,j,hv,h⟩ := b x W hx
    exact ⟨V,j,hv,C.exact g hM h (j.trans i) _ hn⟩

/-- Unconditional upper vanishing on reduced analytic spaces with a Stein
neighbourhood basis. Both the open and the bound are independent of M. -/
theorem proper_vanishing (a : Atlas A) (h : IsProperMap f) (p : Y) :
    ∃ (U : Opens Y) (m : ℕ), p ∈ U ∧
      ∀ {M : SheafOfModules.{0} A.R}, Coherent A.R M → ∀ q : ℕ, m ≤ q →
        IsZero (Open.restrict U (((direct g.ringMap).rightDerived q).obj M)) := by
  obtain ⟨C⟩ := pairCover a h p
  refine ⟨C.base,max 1 C.s.card,C.mem,?_⟩
  intro M hM q hq
  exact ZeroOn.isZero (C.zeroOn g b hM (q := q) (by omega) (by omega))

end Oka.Grauert
