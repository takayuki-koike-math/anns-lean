# Third-party notices

The signed double-sum cancellation in [ManifoldChainComplex.lean](../ANNS/ChapterI/ManifoldChainComplex.lean), `ANNS.SimplexCurrents.alternating_double_sum_zero`, adapts the proof of `AlgebraicTopology.AlternatingFaceMapComplex.d_squared` from `Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean` at the pinned mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Copyright (c) 2021 Joël Riou. All rights reserved. Upstream authors: Joël Riou, Adam Topaz, Johan Commelin. The adapted portion is licensed under [Apache License 2.0](../ThirdPartyLicenses/mathlib-Apache-2.0.txt). It has been changed from a categorical simplicial-object statement to an additive-group finite-sum lemma and applied to the concrete smooth face chains.

This notice and the included third-party license do not choose a license for the rest of this project or for the ANNS source text. The project-wide proposed license remains [LICENSE.proposed](../LICENSE.proposed), subject to the existing [publication preparation](PUBLICATION.md).

## Selected AxiomMath/Stacks proof adaptations

[SheafModuleColimits](../ANNS/ChapterII/SheafModuleColimits.lean) and [SheafModuleStalks](../ANNS/ChapterII/SheafModuleStalks.lean) adapt the sheafification/forgetful-colimit argument and the actual stalk-module construction from [StacksFrontier/Topology/Sheaves/Modules/Colimits.lean](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Topology/Sheaves/Modules/Colimits.lean), blob `8e0952ff94822e059b6c135ce5410d76c4debf83`.

[SheafModuleStalkExactness](../ANNS/ChapterII/SheafModuleStalkExactness.lean) adapts [StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkwiseExactness.lean](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkwiseExactness.lean), blob `9d39785411f26b8a0ab952d769d63867dea587de`.

Both are from AxiomMath/Stacks commit `0fda22615cc667db43a1f335ab21abba659c976e`, licensed by that repository under [Apache License 2.0](../ThirdPartyLicenses/mathlib-Apache-2.0.txt). Upstream attribution is to the AxiomMath/Stacks project and its contributors; these source files carry no additional per-file author/copyright notice. The repository LICENSE blob is `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64`; no root NOTICE file was returned at this commit.

ANNS modifications on 2026-12-08: selected only the required declarations, split the modules, changed namespaces/imports, removed Stacks registration attributes, exposed the colimit-preservation instance and checked the proofs against ANNS's fixed mathlib. The whole Stacks repository is not imported. These third-party portions retain Apache-2.0; the project-wide license decision remains separate. [Source and validation record](CHAPTER_II_REUSE_SOURCES.json).
