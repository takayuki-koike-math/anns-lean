# 論文の Lean 補助資料と併用する用例

[English](PAPER_EXAMPLES.md) · [ANNS Lean](../README.ja.md)

各用例は、対応する論文の公開コードと、その用例で指定する版の ANNS を組み合わせて検査しています。リンク先の実行手順に従って、用例ごとに独立の作業場所を使ってください。これらの論文を利用するために ANNS 本体の依存関係を変更する必要はありません。用例は本体の収録件数に含めていません。

<a id="singular"></a>
## 被約曲線の正則な定義関数と IV.8.15

用例で使用した Lean 補助資料 · T. Koike, [*Ueda-type linearization for singular curves*](https://arxiv.org/abs/2612.09133).

法束が自明で上田の意味で無限型のコンパクト連結被約曲線を複素曲面内で考えます。論文の定理 1.1 から IV.8.15 の正則な定義関数を得る部分が従います。楕円ファイブレーションは扱いません。

[仮定・実行手順](papers/singular/README.ja.md) · [用例](papers/singular/ReducedInfiniteType.lean) · [講義ノート p. 693](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=711)

論文の宣言 [`UedaSupplement.theorem_1_1`](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/UedaSupplement/Theorems.lean#L23-L39)  
用例 `SingularCurveExample.definingFunctionOfOrders`  
[ueda-type-linearization-for-singular-curves @ 9e29e417](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/9e29e4172b6a2d298f1c430183e5362017d9cbe5) · ANNS @ 261e275f（論文の固定版）

<a id="divisor"></a>
## 有限上田型と増大指数の下限 · V.4.6 の応用

用例で使用した Lean 補助資料 · T. Koike & M. Takakura, [*Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*](https://arxiv.org/abs/2612.26812).

複素曲面内の滑らかなコンパクト連結曲線で、法束がユニタリ平坦、Kähler 近傍をもち、上田型が有限の m とします。論文の定理 1.3 (2) により、曲線を除いた近傍で滑らかかつ狭義多重劣調和で、曲線に近づくと +∞ に発散する関数の増大指数の下限は m です。

[仮定・実行手順](papers/divisor/README.ja.md) · [用例](papers/divisor/FiniteGrowthExample.lean) · [講義ノート p. 728](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746)

論文の宣言 [`DivisorNeighborhoods.VersionSeven.theorem_1_3_2_normal`](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteGrowth.lean#L139-L155)  
用例 `DivisorNeighborhoods.VersionSeven.Examples.finiteGrowthThreshold`  
[divisor-neighborhoods @ a7fd736c](https://github.com/takayuki-koike-math/divisor-neighborhoods/tree/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a) · ANNS v0.89.0

<a id="nine"></a>
## 平面三次曲線に沿う9点ブローアップ · 第V章 §6.3

原典 · [Chen–Filip–Sun–Tosatti–Zhang · Corollary 1.2](https://arxiv.org/pdf/2609.26716v1#page=2)

用例で使用した Lean 補助資料 · T. Koike & M. Takakura, [*Ueda-type linearization of global complete intersections in compact Kähler manifolds*](https://arxiv.org/abs/2612.34962).

任意の滑らかな平面三次曲線から出発し、各段階でその時点の曲線上の任意の点を中心にブローアップし、狭義変換をとります。無限近点も許し、9回目の曲面の反標準束が半正値であることを小池・髙倉の Lean を使って示します。

[仮定・実行手順](papers/nine/README.ja.md) · [用例](papers/nine/NinePoint.lean) · [講義ノート p. 752](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=770)

論文の宣言 [`KT3.CI.DP.Flag.metric_of_flag`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPApplication.lean#L62-L74)  
用例 `ANNSExamples.Nine.nine_point_semipositive`  
[ueda-global-complete-intersections @ 385ebde5](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/tree/385ebde59ad3ff9e07451fd3d161b7154105a7a5) · ANNS 論文の固定版 @ db020a5a、v0.89.0 でも検査済み
