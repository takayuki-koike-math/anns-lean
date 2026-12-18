module

public import Oka.SupportTraceUnique

/-! Comparing an arbitrary short exact sequence with a Godement sequence over its first term through a common larger row. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact) (k : ProperSupport f C.X₂)

include e in
theorem left_le : moduleSupport C.X₁ ⊆ moduleSupport C.X₂ := by
  apply support_le
  intro U i s
  apply Cech.inj e.mono_f U
  rw [map_zero]
  exact zero_off C.X₂ i _

include e in
theorem right_le : moduleSupport C.X₃ ⊆ moduleSupport C.X₂ :=
  let _ := e.epi_g
  Parameter.epi_support C.X₂ C.g

include e k in
theorem first : ProperSupport f C.X₁ :=
  Godement.proper_subset k (left_le e)

include e k in
theorem last : ProperSupport f C.X₃ :=
  Godement.proper_subset k (right_le e)

abbrev larger (C : ShortComplex (SheafOfModules.{0} R)) : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk (C.f ≫ Godement.insert (scalars σ c) C.X₂) (cokernel.π _) (cokernel.condition _)

include e in
theorem larger_exact : (larger σ c C).ShortExact := by
  have := e.mono_f
  let u := C.f ≫ Godement.insert (scalars σ c) C.X₂
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel u)
    (inferInstanceAs (Mono u)) (inferInstanceAs (Epi (cokernel.π u)))

include k in
theorem larger_middle : ProperSupport f (larger σ c C).X₂ :=
  Godement.proper_middle (scalars σ c) k

def intoLarger (e : C.ShortExact) : C ⟶ larger σ c C := by
  let u := Godement.insert (scalars σ c) C.X₂
  have := e.epi_g
  have j : C.f ≫ u ≫ cokernel.π (C.f ≫ u) = 0 := by
    rw [← Category.assoc,cokernel.condition]
  exact ShortComplex.homMk (𝟙 C.X₁) u (e.exact.desc _ j) (Category.id_comp _) (e.exact.g_desc _ j).symm

def fromRow (C : ShortComplex (SheafOfModules.{0} R)) : row σ c C.X₁ ⟶ larger σ c C := by
  let b := Godement.map (scalars σ c) C.f
  let v := C.f ≫ Godement.insert (scalars σ c) C.X₂
  have u : 𝟙 C.X₁ ≫ v = Godement.insert (scalars σ c) C.X₁ ≫ b :=
    (Category.id_comp _).trans (Godement.natural _ _).symm
  refine ShortComplex.homMk (𝟙 C.X₁) b (cokernel.map _ _ _ _ u) u ?_
  change b ≫ cokernel.π v = cokernel.π _ ≫ cokernel.map _ _ _ _ u
  simp
end Oka.Grauert.SupportTrace
