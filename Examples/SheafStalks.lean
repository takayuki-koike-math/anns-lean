module

import ANNS.ChapterII.FlabbyModuleSheaves

/-! Consumer examples: recognize an isomorphism from germs, lift a section
locally through an epi, and obtain global lifting when its kernel is flabby. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII.SheafModules
universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

example {F G : SheafOfModules.{u} R} (f : F ⟶ G)
    (hinj : ∀ x : X,Function.Injective (stalkMap R x f).hom)
    (hsurj : ∀ x : X,Function.Surjective (stalkMap R x f).hom) : IsIso f :=
  (isIso_iff_bijective_stalkMap f).mpr (fun x ↦ ⟨hinj x,hsurj x⟩)

example {F G : SheafOfModules.{u} R} (f : F ⟶ G) [Epi f]
    (U : Opens X) (s : G.val.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U) (t : F.val.obj (op V)),
      x ∈ V ∧ f.val.app (op V) t=G.val.map (homOfLE hVU).op s :=
  local_lift_of_epi R f U s x hx

-- The extra flabby-kernel condition is what upgrades local lifting to lifting on U.
example (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact)
    [IsFlabby R S.X₁] (U : Opens X) (s : S.X₃.val.obj (op U)) :
    ∃ t : S.X₂.val.obj (op U),S.g.val.app (op U) t=s :=
  sections_surjective_of_flabby_kernel R S hS U s

-- Kernel formation commutes with the genuine stalk-module functor.
example {F G : SheafOfModules.{u} R} (f : F ⟶ G) (x : X) :
    Nonempty ((stalkFunctor R x).obj (kernel f) ≅ kernel (stalkMap R x f)) :=
  ⟨kernelStalkIso R f x⟩
