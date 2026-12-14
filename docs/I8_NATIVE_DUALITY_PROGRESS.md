# 一般多様体の形式・ホモトピー・カレント双対性 — v0.38.0

この文書はv0.38.0の記録です。v0.39.0では、以下で未完としたLFカレントの立方体計算を進めました。[現在の追加範囲と残作業](I8_LF_CURRENTS_PROGRESS.md)を参照してください。I.8.52全体とI.8全体は未完了です。

今回、Chapter I に **42 モジュール・332 宣言、利用例4件**を追加しました。Euclidean 開集合の計算を、実際の多様体上の形式・台付き形式・カレントへ接続しています。**I.8 全体は未完成です。今回、番号付き項目全体や mini-exercise を新たに完成扱いにはしていません。** 新しい数学的な外部入力は0件で、適用中の入力も0件です。

I.8 の番号付き68項目の状態は、証明済み26、部分対応28、未着手14です。I.8.50・51を未着手から部分対応へ更新しました。

番号ごとの宣言・本文と Appendix のページ・残作業は[定理索引](THEOREM_INDEX.md)と[機械可読の対応表](coverage.json)に記録しています。前回の mini-exercise I.8.38・48・59 を含む成果は[履歴](I8_REGULARITY_DERHAM_PROGRESS.md)に保存しています。

## 今回進めた範囲

| ANNS | 証明した内容 | 利用する入口 |
| --- | --- | --- |
| I.8.41 | 多様体の実際の外微分による複体と、全ての非負次数の核／像の商。引き戻しの合成則、微分との可換性、台付き商から通常の商への写像 | [ManifoldDeRhamComplex](../ANNS/ChapterI/ManifoldDeRhamComplex.lean)、[ManifoldCohomologyPullback](../ANNS/ChapterI/ManifoldCohomologyPullback.lean)、[ManifoldCompactDeRham](../ANNS/ChapterI/ManifoldCompactDeRham.lean) |
| I.8.42、本文 pp.159–160 | 一般の始域・終域多様体に対するスカラー係数の滑らかなホモトピー公式。作用素の構成、滑らかさ、複素線形性、Fréchet 連続性、零次を含むコホモロジー不変性 | [ManifoldHomotopyOperator](../ANNS/ChapterI/ManifoldHomotopyOperator.lean)、[ManifoldHomotopyContinuity](../ANNS/ChapterI/ManifoldHomotopyContinuity.lean)、[ManifoldCohomologyHomotopy](../ANNS/ChapterI/ManifoldCohomologyHomotopy.lean) |
| I.8.43・45 | 全域チャートによる Euclidean 形式との同一視。可縮なチャート標的での原始形式。実際の滑らかな収縮を備えた一般多様体での正次数消滅と H⁰ ≃ ℂ | [ChartDeRhamComparison](../ANNS/ChapterI/ChartDeRhamComparison.lean)、[ChartPoincare](../ANNS/ChapterI/ChartPoincare.lean)、[ManifoldSmoothContraction](../ANNS/ChapterI/ManifoldSmoothContraction.lean) |
| I.8.46、本文 pp.162–164 | 一般多様体の通常コホモロジーの円柱同型。実際の射影と中央断面の引き戻しが互いに逆になる | [ManifoldCylinderCohomology](../ANNS/ChapterI/ManifoldCylinderCohomology.lean) |
| I.8.47、本文 pp.164–165 | 全域チャートで台付き形式の商を同一視。標準立方体を標的とするチャート上で、最高次数は ℂ、他は0。実際の台付き原始と非零な最高次類 | [ChartCompactCohomology](../ANNS/ChapterI/ChartCompactCohomology.lean)、[ManifoldCompactCube](../ANNS/ChapterI/ManifoldCompactCube.lean) |
| I.8.50、本文 pp.169–170 | 次のコホモロジーの Hausdorff 性から、閉値域性と双対性を証明。有限次元の場合の次元等式。スカラー形式と、平行フレームを備えた非自明束に適用。零次の端点も対応 | [FrechetCohomologyDuality](../ANNS/ChapterI/FrechetCohomologyDuality.lean)、[FrechetZeroDuality](../ANNS/ChapterI/FrechetZeroDuality.lean)、[BundleFlatCurrentDuality](../ANNS/ChapterI/BundleFlatCurrentDuality.lean)、[BundleFlatZeroDuality](../ANNS/ChapterI/BundleFlatZeroDuality.lean) |
| I.8.51、本文 p.170 | 滑らかな鎖の積分カレントの類が、既存の周期汎関数に一致。境界鎖に対する符号付き原始を作り、零次を含めて滑らかな鎖のホモロジーからの写像へ降下 | [ManifoldCurrentPeriods](../ANNS/ChapterI/ManifoldCurrentPeriods.lean)、[ManifoldZeroCurrentDuality](../ANNS/ChapterI/ManifoldZeroCurrentDuality.lean)、[ManifoldCurrentHomology](../ANNS/ChapterI/ManifoldCurrentHomology.lean) |

## 実際の多様体上のホモトピー

`ManifoldHomotopy.Data` は、`[0,1] × N` を含む開近傍上の滑らかな写像を持ちます。時間方向への収縮と実際の `mfderiv` による引き戻しを Bochner 積分して、形式上の作用素を構成します。ホモトピー恒等式を仮定として渡す設計ではありません。

チャートで積分を比較して滑らかさを証明し、各点・接ベクトル列での評価から Fréchet 閉グラフ定理を用いて連続性を証明しました。`operatorCLM` はその連続線形写像です。[ManifoldDualHomotopy](../ANNS/ChapterI/ManifoldDualHomotopy.lean)はこれを転置し、強双対の実際の連続汎関数に作用させます。

[ManifoldContractibleCurrents](../ANNS/ChapterI/ManifoldContractibleCurrents.lean)は、滑らかな収縮の下で閉じたコンパクト台カレントの原始を構成し、対応する正の試験形式次数の商の消滅を証明します。ここで扱うのは**全ての滑らかな形式の双対としてのコンパクト台カレント**です。**LF 試験形式の双対である一般カレントの I.8.52 を証明したわけではありません。**

一般の多様体については、滑らかな収縮そのものをデータとして要求します。位相的な可縮性からそれを構成する一般多様体版の近似定理は残っています。一方、前回の Euclidean 開集合版は、位相的な可縮性から端点固定近似を使って収縮を構成済みです。両者の仮定を混同していません。

## チャート・台付き形式・立方体

`ChartOpenForms.equiv` と `ChartCompactForms.equiv` は、それぞれ実際の多様体上の形式と Euclidean 座標表示を双方向に変換します。チャートの始域が多様体全体であることを要求します。逆方向の零拡張の滑らかさ、台の包含関係、両側逆、外微分との可換性を証明し、全次数のコホモロジー同型へ降ろしています。

`ManifoldCompactCube.topEquiv` は標準立方体チャートでの最高次の商を ℂ と同一視します。`topClass_one_ne_zero` は具体的な生成類が零でないことを、`primitive_off_top` は最高次数以外の閉形式に実際の台付き原始があることを証明します。`top_exact_iff` は最高次数の完全性を積分汎関数の零条件で判定します。

この汎関数は座標の反復積分を運んだものです。一般の向き付き多様体の内在的な積分との照合は未完了です。一般の固有な滑らかな写像については、[ManifoldCompactPullback](../ANNS/ChapterI/ManifoldCompactPullback.lean)で台付きコホモロジーの引き戻し、合成則、微分同相不変性を証明しました。

## 平坦束と双対性

[BundleLocallyConstantConnection](../ANNS/ChapterI/BundleLocallyConstantConnection.lean)の `LocallyConstantFrames` は、実際の開いた重なり上での双対フレーム遷移関数の局所定数性です。重なりの外への延長には局所定数性を要求しません。そこから微分が零であることを導き、`locallyConstantAtlas` で零接続行列を持つ接続を構成します。ゲージ変換則、`D² = 0`、カレントの微分の二乗が零になることを証明しています。

双対性の解析的な部分では、I.6 で証明済みの開写像定理・有限余次元の閉値域定理と mathlib の Hahn–Banach による拡張を使っています。次のコホモロジーの Hausdorff 性から閉値域性を導くため、それを追加条件として要求しません。有限次元版でも Hausdorff 性を別に仮定しません。非零の次数符号を除く商の同型は `SignedDualCohomology` で構成し、評価ペアリングを保つことを証明しました。

零次では閉0形式の核と、1形式の双対から来る符号付き境界の余核を直接使います。仮の負次数空間は挿入していません。ただし、全てを多様体次元による `n-q` の一つのカレント複体にまとめ、全ての端次数を同一視する API は残っています。抽象的な GLᵣ(ℂ)-平坦 Cousin 束を今回の native な滑らかな接続アトラスに移す一般的な同一視も残るので、I.8.50 全体は `partial` としています。

## 利用例

- [NativeManifoldHomotopy](../Examples/NativeManifoldHomotopy.lean)：抽象的な一般多様体を保ったまま、連続な原始作用素と円柱同型を使用。
- [NativeCompactCube](../Examples/NativeCompactCube.lean)：実際の台付き原始、非零な最高次類、商での逆写像。
- [FrechetDuality](../Examples/FrechetDuality.lean)：有限次元から Hausdorff 性を内部で導く入口、次元等式、符号付き評価、零次双対性。
- [NativeFlatDuality](../Examples/NativeFlatDuality.lean)：非自明でもよい native な束の局所定数遷移から接続を構成し、正次数・零次の双対性を使用。

## 残る仕事と検証

次の主要な依存関係は、一般多様体・平坦束の積分と Mayer–Vietoris の整合、I.8.49 の大域的 Poincaré 双対性、I.8.52 の LF カレントの局所補題、I.8.53–54 の比較です。I.8.52 では、既存の台付き円柱補正ホモトピーの LF 連続性と、立方体での反復・転置を詰める必要があります。

前半の一般の部分多様体・境界付き Stokes、I.8.29–36・40 の任意の楕円型主シンボルと大域的な定義域・Fredholm・Green の照合、一般 Hodge 理論も残っています。I.8.38・48・59 の既存の Appendix 対応は保持し、今回それ以外の演習全体を完成と数えてはいません。章末問題の残る依存関係も索引に保持しています。

三角形分割の存在はユーザー承認済みですが、適用中の入力にはしていません。Lee D.5 は以前に証明へ置き換え済みです。今回も証明の代わりの新しい入力は導入していません。[検証記録](VERIFICATION.md)には全体ビルド・全利用例・公理依存監査と、独立した配布 ZIP 再ビルドの記録を置きます。
