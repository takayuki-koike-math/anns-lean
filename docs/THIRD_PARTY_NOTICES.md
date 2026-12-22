# Third-party notices

The [project license](../LICENSE) covers ANNS Lean software. The lecture notes and other reference texts are separate.

## mathlib

The signed double-sum cancellation in [ManifoldChainComplex.lean](../ANNS/ChapterI/ManifoldChainComplex.lean), `ANNS.SimplexCurrents.alternating_double_sum_zero`, adapts the proof of `AlgebraicTopology.AlternatingFaceMapComplex.d_squared` from `Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean` at the pinned mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Copyright (c) 2021 Joël Riou. All rights reserved. The upstream authors are Joël Riou, Adam Topaz and Johan Commelin. The adapted portion is licensed under [Apache License 2.0](../ThirdPartyLicenses/mathlib-Apache-2.0.txt). It has been changed from a categorical simplicial-object statement to an additive-group finite-sum lemma and applied to the concrete smooth face chains.

## Selected AxiomMath/Stacks proof adaptations

[SheafModuleColimits](../ANNS/ChapterII/SheafModuleColimits.lean) and [SheafModuleStalks](../ANNS/ChapterII/SheafModuleStalks.lean) adapt the sheafification/forgetful-colimit argument and the actual stalk-module construction from [StacksFrontier/Topology/Sheaves/Modules/Colimits.lean](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Modules/Colimits.lean), blob `8e0952ff94822e059b6c135ce5410d76c4debf83`.

[SheafModuleStalkExactness](../ANNS/ChapterII/SheafModuleStalkExactness.lean) adapts [StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkwiseExactness.lean](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkwiseExactness.lean), blob `9d39785411f26b8a0ab952d769d63867dea587de`.

Both are from AxiomMath/Stacks commit `0fda22615cc667db43a1f335ab21abba659c976e`, licensed by that repository under [Apache License 2.0](../ThirdPartyLicenses/mathlib-Apache-2.0.txt). Upstream attribution is to the AxiomMath/Stacks project and its contributors. These source files carry no additional per-file author/copyright notice. The repository LICENSE blob is `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64`. No root NOTICE file was returned at this commit.

On 2026-12-08, the ANNS project selected only the required declarations, split the modules, changed namespaces/imports, removed Stacks registration attributes, exposed the colimit-preservation instance and checked the proofs against ANNS's fixed mathlib. The whole Stacks repository is not imported. These portions retain their original Apache-2.0 license. [Source and validation record](CHAPTER_II_REUSE_SOURCES.json).

## Oka and Ueda-type linearization

The [Oka library](../Oka) and its [root module](../Oka.lean) come unchanged from Takayuki Koike’s [Oka 0.1135.0](OKA_SOURCES.json). Of its 4,276 modules, [Chapter III](CHAPTER_III_SOURCES.json) imports 150 directly and uses 2,760 including dependencies. The [file mapping](oka-connections.json) identifies the contributions integrated into the Chapter III namespace.

Parts of Oka adapt work from Takayuki Koike’s [Ueda-type linearization for singular curves](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves), distributed under [Apache License 2.0](../LICENSE). The adaptations use a development snapshot (Round 84). They generalize arguments about analytic germs, parameterized Cauchy integrals, Weierstrass division and relations among holomorphic functions to finite-dimensional spaces. The [porting notes](OKA_PORTING.ja.md) list the original modules and changes, with [source hashes](Round84.sha256). The Ueda project is not a build dependency.

## Ueda theory

Copyright © 2026 Takayuki Koike. The supporting Lean modules in `UedaTypeLinearization/` come from the [published supplement on singular curves](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc), under the [Apache License 2.0](../ThirdPartyLicenses/UedaTypeLinearization-Apache-2.0.txt). See the [source record](UEDA_SOURCES.md) for the adaptation of the Siegel import.
