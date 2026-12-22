# III.2.150–154　強・弱 q 凸性と完備性

ANNS v1.2 pp.495–496。入口は `import ANNS.ChapterIII.QConvexSpaces`。
[利用例](../Examples/QConvexSpaces.lean) と [依存検査](../Verification/QConvexSpacesAudit.lean)。

名前空間は `ANNS.ChapterIII.QConvexity`。添字 q は自然数で、原文の範囲は 1 ≤ q。多様体の主張を局所環付き空間に適用するには `example_2_31_i m` を使う。

* 150 の `pass_iff` は Levi 形式の正または非負の固有値数による条件を、指定された次元の部分空間における条件と同定する。q が次元を超えれば `vacuous`。`at_iff_patch` は局所埋込みの独立性、`manifold_iff` と `reduction_iff` はチャートと被約化への対応を表す。[De4, IX (2.5), (2.6)]。
* 151 の `QConvex` と `QComplete` は滑らかな排尽関数による定義。`weak_iff` では例外コンパクト集合上で定数となる滑らかな凸関数を合成する。`Flatten.cut` の一階・二階の導関数の符号、無限遠の発散、合成後の Levi 形式の評価までを含む。
* 152 の `strong_ball_q` は −log(R² − |z|²) を使う。コンパクトなら `compact_weak`。正の次元なら `compact_positive` が強 1 完備性を否定する。局所的な `isolated_max` では周囲の空間で中心からの距離の二乗を小さな係数で引き、III.2.91 の証明で用いた局所最大値原理から孤立性を得る。強 1 完備と Stein の同値に依存しない。`Restriction.closed_complete` と `Restriction.closed_convex` が閉部分空間への制限、`ideal_complete`, `ideal_convex` は定義イデアル層による形。[De4, IX (2.9)]。
* 153 の `lemma_2_153` は純次元の場合。弱 1 完備性から下限 1 の滑らかな psh 排尽を得て、III.2.113 の `ofExhaustion_complete` を使う。特異計量の正則化は不要。
* 154 の `RealModel.strong_n` は純次元 n ≥ 1 の非コンパクト連結複素多様体について強 n 完備性を示す。実化した接束上の J 不変計量と I.8.66 の調和埋込みを使い、臨界点における Levi 形式の正の方向を得る。排尽関数の凸合成で全点に広げる。開 Riemann 面は `RealModel.open_surface`。

固定版の依存関係で検証できるよう、強 1 完備性の定義と標準球の部分を分離した。ユークリッド座標の表示に正規化の import は不要だった。コンパクトの場合の否定には上記の局所補題を使った。開多様体の証明は強 n 完備性までを採用した。新規外部入力なし。

## Oka 担当から受領した証明

次の識別子は接続用分冊の名前、右は受領時の SHA256SUMS の SHA-256。原本と各項目を照合した。Lean のビルドには下記の分冊を別途ダウンロードする必要はない。

* `euclidean-potentials`  `ba61c7d1c3c5e3f1244bfbc09a4252a51005f303896d6cc562f607968f8780ce`
* `q-convex-charts`  `742bba5a54bdaaf33dcafbb1a2f969632f03229a040ecb9b0d53ecc30f7345f3`
* `weak-q-complete`  `8ade27652a6b57e36cce1cc8e3bf0b74c46f418e5b10c911b8b939afae92703e`
* `closed-q-complete`  `f9acf383e45bd057fa5f96387473fc7beae155d67ff548dc986c2fbba6497f82`
* `weak-one-exhaustion`  `05bdd8bf11cc4ea7804275856f079ab40d07a1dc304ed3e0b1d933e165c85412`
* `levi-convexification`  `bb52e8a7fac198de9d01113699b34d44c3d89f1d2552cdc754ac5023b60c1faf`
* `real-hermitian`  `7ce5cef308508cefe40555560f32de40e34452234ea573c5560b6fc8d3555a1b`
* `harmonic-energy`  `3d91c6512e1822dd496469b9e2734cb8e6e63b6e268aba9c04d0bd58283e2b4c`
* `open-manifold-complete`  `85c2f26580a55bc41fad80ddeabd5f48828af5cd844f78e047602507c56221d3`
