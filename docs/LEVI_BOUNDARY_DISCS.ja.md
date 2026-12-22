# III.2.148–149　境界の Levi 形式と解析円板

ANNS v1.2 pp.494–495、Appendix pp.903–904。入口は `import ANNS.ChapterIII.LeviBoundaryDiscs`。
[利用例](../Examples/LeviBoundaryDiscs.lean) と [依存検査](../Verification/LeviBoundaryDiscsAudit.lean)。

`ANNS.ChapterIII.Cartan.Boundary` を開く。側は `Side Ω ρ x` が指定する ρ < 0。その符号で Levi 固有値を読む。

* 148 の `Supporting.positive_pole` は正の固有値だけの場合に消滅点を通る正則な支持超曲面と局所的な逆数の発散を与える。元の座標で線形という条件は置かない。負固有値があれば `Supporting.negative_discs` により同じ半径で閉円板を動かせる。円周の合併は領域内でコンパクト、中心は境界点へ近づく。`Chart.Fits.maximum` は各円周と全円周における最大値を結び、`negative_not_convex` は領域の正則凸性を否定する。
* Mini-Exercise 149 の `Concavity.NegativeBoundary.constant` は任意の多様体チャートで負の固有値を仮定する。Appendix の通り閉包上で最大点を選び、境界であれば中心以外が内部に入る解析円板を通す。ここでは負の Levi 方向と正則二次補正から円板の芽を直接作る。一変数の最大値原理で同じ値をとる内点へ移り、一致の定理で連結開近傍全体に広げる。`section_eq` は構造層の元の等式、`constants_bijective` は定数射の全単射。
* 領域は空でないこと、閉包のコンパクト性、閉包を含む開近傍の連結性を使う。領域自身の連結性は不要。

局所円板の議論に必要な正則凸包とコンパクト逆像の定義・補題を分離した。149 では負の二次評価から直接穿孔円板の包含を得る。大域的な Levi 問題の解決や正則凸性からの Stein 判定は使わない。新規外部入力なし。

## Oka 担当から受領した証明

次の識別子は接続用分冊の名前、右は受領時の SHA256SUMS の SHA-256。原本と各項目を照合した。Lean のビルドには下記の分冊を別途ダウンロードする必要はない。

* `grauert-bumping`  `fc5849694e64f6386807078749db5afa6c04c81726ee52e6bc38ebe9d27932f6`
* `cartan-holomorphy`  `996c5dac99e2ad428690301ba4f46b76f52412e2e46aeabafc51606041fad1d5`
* `cartan-local-boundary`  `ce11837e337af1d293a3abfda2910517c82de31833d2cbc92b0a6b4a0a2f05d6`
* `cartan-levi`  `5bc1ba75bcdbaaa76a15f5424d2d8ee5ff202ad1f79ab78f7bec09d93f4b6270`
* `boundary-discs`  `d84b84f671e6d08b1bb99bff9bbc7c5667def0afbc155a9df27430cff3e3a436`
* `concave-maximum`  `39543ca384b80a2f5531ad6249ee0b436579fb6775b8f62d1e5e4383293b5db6`
