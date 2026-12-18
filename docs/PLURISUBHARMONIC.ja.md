# III.2.80–81　多重劣調和関数と複素 Hessian

ANNS v1.2 pp.446–447。入口は `import ANNS.ChapterIII.PlurisubharmonicFunctions`。
[利用例](../Examples/PlurisubharmonicFunctions.lean) と [依存検査](../Verification/PlurisubharmonicFunctionsAudit.lean)。

`ANNS.ChapterIII.Plurisubharmonic` を開く。実数値関数 f を上半連続性や劣調和性の述語に渡すには `Plane.ofReal f`、複素 Hessian に渡すには `Hypersurface.lift f` を使う。複素数値の半正定値行列を扱う箇所では `open scoped ComplexOrder` を指定する。

## 定義 III.2.80 と式 (171)

`Psh U u` は `u : E → WithBot ℝ` の U 上での上半連続性と、各アフィン直線の逆像での I.9 の劣調和性を記録する。直線の方向の条件は v ≠ 0。`bottom` で恒等的に −∞ でもよく、`discrete` は零次元を扱う。

`disk_iff` は開集合上で、閉円板を使った定義との同値を与える。式 (171) の `formula_171` では全ての実数 b に対して下側を b で切り詰める。拡張平均による同値と通常の積分への復帰は [III.2.82–84](PLURISUBHARMONIC_CURRENTS.ja.md) の `disk_extended_iff`、`formula_171_finite` を使う。

* `finite_max`、`finite_sum` と `Psh.scale_pos` が代数操作を扱う。空の族の最大値は −∞、和は 0。
* `decreasing` は各点で単調減少する列の下限に適用する。下が −∞ に発散する場合も含む。
* `locality` と `Psh.congr` は開近傍での検査と定義域上の関数の差し替えに使える。

## 命題 III.2.81

`Plane.criterion` は C² 関数について一変数の円周平均条件と実 Laplacian の非負性を結ぶ。二次の Taylor 評価と円の四分の一回転を利用し、逆向きには ε|z|² を加えてから単調に下げる。`line_hessian` で複素直線に制限した実 Laplacian の 1/4 を複素 Hessian の方向評価と同定する。

`psh_lines` は全方向での非負性、`proposition_2_81` は半正定値行列、`proposition_2_81_form` は III.1.7(iii) の (1,1) 形式による判定を与える。I.8.59 の正の Laplace–Beltrami 作用素と、ここでの実 Laplacian には符号の違いがある。
