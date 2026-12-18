module

public import Oka.ProperBaseEquiv
public import Oka.StalkOpenEquiv

/-! Functoriality of restriction of sections from a stalk and of the zeroth derived identification. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperAt f p)

abbrev im (q : ℕ) := ((direct σ).rightDerived q).obj M

abbrev source (q : ℕ) := G c (im σ M q) p

abbrev target (f : TopCat.of X ⟶ TopCat.of Y) (p : Y)
    (M : SheafOfModules.{0} R) (q : ℕ) := (trace f p M).H q

variable {M}

abbrev leftMap (a : M ⟶ N) (q : ℕ) : source σ c p M q →ₗ[ℂ] source σ c p N q :=
  morph c p (((direct σ).rightDerived q).map a)

abbrev traceMap (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (a : M ⟶ N) :
    trace f p M ⟶ trace f p N :=
  CompactTrace.map (Fiber f p) ((SheafOfModules.toSheaf R).map a)

abbrev rightMap (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (a : M ⟶ N) (q : ℕ) :
    target f p M q →+ target f p N q :=
  Sheaf.H.map (traceMap f p a) q

theorem stalk_natural (a : M ⟶ N) (x : G c (push σ M) p) :
    stalk σ c p N h (morph c p ((direct σ).map a) x) =
      aa (traceMap f p a) ⊤ (stalk σ c p M h x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,stalk_germ,stalk_germ]
  exact CompactTrace.restrictTop_natural (Fiber f p) ((SheafOfModules.toSheaf R).map a)
    (pre f U) (contained p f hu) (upstairs σ M U s)

omit [T2Space X] in
theorem zeroth_natural (a : M ⟶ N) (x : source σ c p M 0) :
    StalkModule.ofIso c p (Grauert.zeroth σ N) (leftMap σ c p a 0 x) =
      morph c p ((direct σ).map a) (StalkModule.ofIso c p (Grauert.zeroth σ M) x) := by
  have he : ((direct σ).rightDerived 0).map a ≫ (Grauert.zeroth σ N).hom =
      (Grauert.zeroth σ M).hom ≫ (direct σ).map a := by
    rw [← cancel_epi (Grauert.zeroth σ M).inv,← Category.assoc,Canonical.zeroth_natural,
      Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc]
  exact (ComplexStalk.comp c _ _ x).symm.trans
    ((congrArg (fun u => morph c p u x) he).trans (ComplexStalk.comp c _ _ x))
end Oka.Grauert.ProperBase
