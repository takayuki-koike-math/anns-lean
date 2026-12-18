# III.2.82–84　局所可積分性、カレントと正則引き戻し

ANNS v1.2 pp.446–448。入口は `import ANNS.ChapterIII.PlurisubharmonicCurrents`。
[利用例](../Examples/PlurisubharmonicCurrents.lean) と [依存検査](../Verification/PlurisubharmonicCurrentsAudit.lean)。

先頭の名前空間は `ANNS.ChapterIII`。座標での主張は `Plurisubharmonic`、その中の `Mollifier` は正則化、`Representation` はテスト関数とカレントを扱う。多様体では `ComplexGeometry.Atlas` を使う。

## III.2.82 の入口

|手元にある仮定|使う定理|結論|
|---|---|---|
|連結開集合で多重劣調和、ある点で有限|`proposition_2_82_L1`|局所可積分、ほとんど至る所有限、特異集合の内部は空|
|同上、座標空間で 1 ≤ n|`Representation.psh_current`|局所可積分な実関数による表示と √−1∂∂̄ の半正値性|
|局所可積分な実関数、1 ≤ n|`Representation.proposition_2_82`|半正値性と一意な多重劣調和代表の存在が同値|
|二つの多重劣調和関数がほとんど至る所で一致|`unique_ae`|開集合の各点で一致|
|滑らかな減少列が必要|`Mollifier.decreasing_approximation`|点の開近傍、滑らかな多重劣調和関数列、各点での下限の等式|

`realValue` は −∞ の点に実数 0 を代入する。この選択は有限性をほとんど至る所で示した後の L¹ 同値類には影響しない。`RepOn Ω f u` は Ω 内での多重劣調和性と、制限測度に関して u が f にほとんど至る所一致することの組。関数を周囲の座標空間全体で表すので、一意性は Ω 上の `EqOn` である。開集合に連結性が要るのは一つの有限な点から全域に伝播させる段階である。

## 証明の要点と再利用

1. 式 (171) の平均を下側切断の下限で定義した。`formula_171_finite` では中心が有限なら円周上で通常の積分に戻せる。位相回転の Haar 不変性で方向を積分し、球平均と一意性を得る。
2. `Mollifier.kernel` はユークリッド長の二乗から構成した非負の滑らかな核。積分は 1。台は Lean の座標最大ノルムによる閉単位球にも入る。下側を −j で切り詰め、半径を r/(j+1) にした `approx` は −∞ の成分にも使える。単調性は I.9 の `Radial.circle_mono` に帰着する。
3. `Representation.iddbar_current` は III.1 のカレント上の ∂ と ∂̄ から係数行列 `entries` を得る等式。`positive_iff` は正のテスト関数に非負の値を取る複素線形汎関数を、Ω 内で局所有限な正測度で表す。滑らかなテスト関数から連続な台付き関数に Riesz の拡張定理で延長し、mathlib の `RealRMK.integral_rieszMeasure` を使う。`current_criterion` が III.1.5–6 の半正値性と実方向のテストを結ぶ。
4. 順方向は `trace_ibp` による二度の部分積分と、テスト関数の台での優収束。逆方向は `trace_convolve` で平滑化した関数の複素 Hessian を調べ、`smooth_commute` で二つの正則化の順序を交換する。極限が元の同値類を表すことには mathlib の Lebesgue 微分定理を適用した。局所 L¹ ノルム収束を経由せずに得られる。

## III.2.83 と III.2.84

`proposition_2_83` では写像の階数の仮定は不要。減少列に滑らかな場合の連鎖律を適用する。`Atlas.psh_cover` で一点ごとに一つの許容チャートを使えば十分で、`Atlas.psh_coords` からすべての許容座標での結果を取り出せる。`Atlas.PshOn.integrable_coords` は各連結成分に有限な点があるときの局所可積分性。

`Atlas.lemma_2_84` の入力は任意の実数値関数。両符号が多重劣調和なら連続である。`Mollifier.mean_fixed` で元の関数がその正則化に等しいため滑らかで、III.2.81 を使える。
