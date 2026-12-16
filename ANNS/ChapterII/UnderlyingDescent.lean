module

public import ANNS.ChapterII.UnderlyingFlasque
public import ANNS.ChapterII.FlabbyAcyclic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # ANNS II.3.66. Comparing the two long exact sequences. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Underlying

universe u

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext enough
variable {X : TopCat.{u}} {F G : AbSheaf X} {n : ℕ}

open SheafModules
attribute [local instance] ANNS.ChapterII.sections_additive
variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {S T : ShortComplex (SheafOfModules.{u} R)}


abbrev D (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (n : ℕ) :=
  sheafCohomology X R ⊤ n

abbrev forgetAb (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    SheafOfModules.{u} R ⥤ AbSheaf X := toTopSheaf R

abbrev H (M : SheafOfModules.{u} R) (n : ℕ) := Hs ((forgetAb R).obj M) n

abbrev δ (h : S.ShortExact) (n : ℕ) :=
  derivedBoundary (SheafOfModules.evaluation.{u} R (op ⊤)) h n

theorem forgetExact (h : S.ShortExact) : (S.map (forgetAb R)).ShortExact :=
  h.map_of_exact (toTopSheaf R)

abbrev δ' (h : S.ShortExact) (n : ℕ) : H S.X₃ n →+ H S.X₁ (n+1) :=
  connectingS (forgetExact h) n

theorem onto (h : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    Function.Surjective (δ h n) := by
  exact (ModuleCat.epi_iff_surjective _).mp
    ((proposition_3_47_iii _ h n).2.2.epi (sheafCohomology_injective X R ⊤ S.X₂ n))

theorem onto' (h : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    Function.Surjective (δ' h n) := by
  intro z
  have : TopCat.Sheaf.IsFlasque (S.map (forgetAb R)).X₂ := injective_isFlabby R S.X₂
  exact Sheaf.H.longSequence_exact₁ (forgetExact h) z (flasque_zero _ n _) rfl

theorem kernel_iff (h : S.ShortExact) (x : (D R n).obj S.X₃) :
    δ h n x = 0 ↔ ∃ y : (D R n).obj S.X₂, (D R n).map S.g y = x := by
  obtain ⟨hz,he⟩ := (proposition_3_47_iii (SheafOfModules.evaluation R (op ⊤)) h n).2.1
  refine ⟨(ShortComplex.moduleCat_exact_iff _).mp he x,?_⟩
  rintro ⟨y,rfl⟩
  exact ConcreteCategory.congr_hom hz y

structure Level (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (n : ℕ) where
  equiv : ∀ M : SheafOfModules.{u} R, (D R n).obj M ≃+ H M n
  natural : ∀ {L M : SheafOfModules.{u} R} (f : L ⟶ M) (x : (D R n).obj L),
    equiv M ((D R n).map f x) = Sheaf.H.map ((forgetAb R).map f) n (equiv L x)

variable (e : Level R n)

theorem Level.vanish (h : S.ShortExact) (x : (D R n).obj S.X₃) :
    δ' h n (e.equiv S.X₃ x) = 0 ↔ δ h n x = 0 := by
  rw [kernel_iff h]
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := connectingS_kernel (forgetExact h) _ hz
    obtain ⟨t,rfl⟩ := (e.equiv S.X₂).surjective y
    refine ⟨t,(e.equiv S.X₃).injective ?_⟩
    rw [e.natural]
    exact hy
  · rintro ⟨y,rfl⟩
    rw [e.natural]
    exact connectingS_zero (forgetExact h) _

end ANNS.ChapterII.Underlying
