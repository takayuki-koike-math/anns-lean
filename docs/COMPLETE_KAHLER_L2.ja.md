# III.2.107–108　完備 Kähler 多様体上の L² 存在定理

ANNS v1.2 pp.460–461。入口は `import ANNS.ChapterIII.CompleteKahlerL2`。
[利用例](../Examples/CompleteKahlerL2.lean) と [依存検査](../Verification/CompleteKahlerL2Audit.lean)。

## 解を得るには

`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge` を開く。純次元のアトラスに対する基底計量を g、正則ベクトル束の滑らかな Hermite 計量を h とする。Hausdorff、σ コンパクト、Borel 可測構造を使う。連結性とコンパクト性は不要。正の反正則次数は q+1 と書く。

| 結論 | 入口 | 必要なデータ |
|---|---|---|
| III.2.107 | `theorem_2_107`、`compact_existence` | 完備 Kähler 計量、正の定数 c、曲率下界 `Bounds`、閉じた L² 切断 |
| (180) | `formula_180` | 弱方程式を全テストとの内積で書く場合 |
| III.2.108 | `remark_2_108` | 各点で正の c と同じ曲率下界、`weight` の可積分性。連続な c にも適用できる |
| (181) | `formula_181`、`cost_181` | Hilbert 随伴の定義域と次の作用素の核の共通部分 |
| 逆曲率と最小解 | `inverse_solution`、`minimal_solution` | 各点で `PositiveA` かつ `inverseWeight` 可積分、または一般の `Cost` |

`Bounds` と `PositiveA` は各表示の各点で型の合う任意の係数に対する曲率行列の条件。`inverseA_left` と `inverseA_right` は点ごとの逆作用素の両側逆性を示す。解と右辺の関係は最大作用素 `dolbeault` のグラフで指定する。`weak_iff` からコンパクト台の滑らかなテスト切断による表示に戻せる。掛ける順序は mathlib の内積が第 2 変数線形であるため ANNS の点ごとの内積と逆になる。

## 測度と定義域

* `L2Forms` はコンパクト台の滑らかな切断の完備化。III.2.105 の実際の体積と点ごとの積を使う。`Fibre` は点で零となる元を除いたファイバー。`atFibre_onto`、`sectionOf_rep`、`Represents.square`、`represents_eq_iff` により可積分な二乗ノルムとほとんど至る所での一意性が得られる。任意の局所可測データから完備化に入れるには `Represents` の近似条件を確かめる必要がある。
* `Fundamental.Metric.Complete` は滑らかな実 Riemann 計量の長さ距離についての完備性。成分間の距離は無限大でよい。I.8.63 で用いた距離の平滑化を一般の実モデルと拡張距離に移し、`ExtendedCutoff.complete_small_cutoffs` から `DisplayProbe.small_cutoffs` を得る。任意のコンパクト集合上で正確に 1、勾配は指定した ε 以下。
* `DisplayProbe.ChernPart.comm_bound_sq` は正規直交枠での外積と縮約の反交換式から交換子の二乗を ε²/2 倍で評価する。随伴の誤差は `gradient_B`。`Friedrichs.System.identity` の平行移動、積分順序交換、部分積分から `Friedrichs.vanishing` を証明し、変数係数を含む局所表示とその転置に適用する。座標近傍内での零延長と分割の一を使う。
* `chern_graph`、`chern_adjoint_graph`、`adjoint_of_complete`、`hol_adjoint_of_complete` と `simultaneous_dolbeault`、`simultaneous_hol` には完備 Hermite 計量で十分。Kähler 条件は曲率評価で使う。`formula_178_joint` と `formula_178_bottom` では半正値のとき、部分列の各点収束と Fatou の補題により積分可能性も同時に得る。
* 存在定理は I.6.19–20 の値域判定を `L2Existence.range_bound` で定量化し、閉核への直交射影を使う。閉核上の評価には連続な左辺を同時近似で極限に移せば足りる。非負の曲率密度そのものを積分する上記の Fatou 版も独立に参照できる。

[De4, Chapter VIII] の Friedrichs の補題、完備計量上の近似定理、L² 解の存在、および同時近似を与える `Core` を外部入力に加えていない。
