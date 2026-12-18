# III.2.93　多重極集合

ANNS v1.2 pp.451–452。入口は `import ANNS.ChapterIII.PluripolarSets`。
[利用例](../Examples/PluripolarSets.lean) と [依存検査](../Verification/PluripolarSetsAudit.lean)。

`ComplexGeometry.Atlas` の `Pluripolar` と `LocallyCompletePluripolar` は各点で連結開近傍を選び、定義関数が有限になる点を一つ要求する。
`CompletePluripolar` は各連結成分ごとに非自明な大域関数を要求する。
`definition_2_93` では局所条件にも成分ごとの非自明性を課して近傍の連結性を外せる。

* `Pluripolar.null` は可測性を別に仮定せず、任意の許容チャートと Haar 測度で零測度を与える。
* `Pluripolar.determines` は多重極集合の外で一致する多重劣調和関数の一意性。III.2.82 の一意性を使い、成分上で恒等的に −∞ の場合も含む。
* `analytic_pluripolar_iff` は解析的部分集合について、連結成分を含まないこと、多重極性、局所完全多重極性の同値を示す。
  `analytic_potential` で III.2.27 の切断を Mini-Exercise III.2.89 の対数に代入し、III.2.83 の有限値点の稠密性から内点集合の閉性を得る。
