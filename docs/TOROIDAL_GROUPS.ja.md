# III.2.202　トロイダル群と直線束

ANNS v1.2 p.548 の Remark III.2.202。入口は `import ANNS.ChapterIII.ToroidalGroups`、名前空間は `ANNS.ChapterIII.Kazama.Toroidal` です。[用例](../Examples/ToroidalGroups.lean)には、数値条件からの判定と、実際の直線束に適用する例があります。

## 原文と使い方

* `remark_2_202_of_norm ha h` は原文どおり `ha : 1 < ‖a‖` と `h : Irrational θ` を取ります。開被覆の半径を指定する場合は `remark_2_202 R h` を使います。後者は `Mθ` がトロイダル群であることも返します。
* `theta_for_positive R t` は漸近的正のとき任意の正則直線束をテータ因子で表示します。`wild_for_zero R t` は漸近的零のときそのように表示できない直線束の存在を返します。`wild_factor` と `theta_exp` で、反例を加法的な保型因子の指数から取れます。
* `theta_for_diophantine` は I.4 の Diophantine 条件からの十分性、`strict_theta` は逆の反例、`residual_wild` は実数の残留集合上でのワイルド性です。ここで θ が有理数の場合を漸近的零に含めません。
* `theta_H1` は III.2.198 の一次コホモロジーと商位相に対し、テータ群、有限次元性、Hausdorff 性の同値を与えます。正の場合は ℂ への位相線形同型も返します。

## 証明の構成

1. `groupModel` は ℂ² を (2πi,0), (0,2πi), (log a,2πiθ) の生成する離散部分群で割った群と、III.2.198 の曲面を同一視します。`good_proj`、`plus_good`、`inverse_good` が局所正則性を照合し、`no_functions` は大域正則関数が定数であることを示します。
2. `Multipliers.lineOf` は保型因子を III.2.12–13 の正則直線束の同型類に送ります。`Multipliers.surj` は全射性、`Multipliers.equal_iff` は枠の変更との対応です。`pic_trivial` は ℂⁿ 上の直線束の自明性を、(193)、定理 B、可縮空間での整数係数消滅から示します。任意の被覆から共通細分へ移る箇所で章末問題 II.3(ii) を使います。
3. 最初の二つの周期について、(ℂ*)² 上での Cartan B と II.3.79 から同時に原始関数を得ます。第三の周期の差分方程式は円環上の Laurent 分解・回転作用素に帰着します。`solvable_iff` が必要十分性、`summand_criterion` が加法的保型因子の定数化との照合です。
4. `Factor.IsTheta` は各周期について一次以下の複素アフィン式の指数である条件です。対数の交換差を一次式で消去し、逆向きは対称な一次の部分を二次式の差で消去します。`theta_iff` はすべての乗法的保型因子のテータ表示と (233) の同値、`theta_iff_TT` は符号付き格子評価との照合です。

原文 [AK, §2.2]、[Koike, §7.1](https://arxiv.org/pdf/2308.03761#page=25)、[トロイダル群の定義と条件、§§3.4, 4.1–2](https://webdoc.sub.gwdg.de/ebook/e/2002/hannover/pr297.pdf#page=8) を参照しました。任意次元の分類定理を仮定せず、この族について証明しています。[依存検査](../Verification/ToroidalGroupsAudit.lean)。
