# III.2.133　乗数イデアル層と茎

ANNS v1.2 pp.481–482。入口は `import ANNS.ChapterIII.MultiplierIdeals`。
[利用例](../Examples/MultiplierIdeals.lean) と [依存・公理の検査](../Verification/MultiplierIdealsAudit.lean)。

## 定義の使い方

`ANNS.ChapterIII.ComplexGeometry.Multiplier` で `Near μ φ f x` は、x のある開近傍で |f|² exp(−φ) の積分が有限であることを表す。指数は原文の規約に従う。
`ideal A hφ` は構造層のイデアル層 `DefiningIdeal A.object`。重みの指数の概可測性を `Admissible` として受け取る。多重劣調和な重みなら `psh_admissible` がこの条件を示すので、`pshIdeal μ hu` を直接使える。開集合の場合はその開集合のアトラスを使う。

* `on_open` は切断の条件、`at_germ` と `at_function` は茎での同値。正則な代表元を取り替えても所属が変わらない。
* `polar_stalk` は −∞ に等しい近傍で零イデアルを与える。用いる測度は各非空開集合で正とする。`bounded_stalk` は局所有限測度の下で局所有界な重みに全イデアルを与える。
* `shift` は有界摂動、`shift_continuous` は連続関数の加算、`independent` は Hermitian 計量の体積の変更に対する不変性を与える。
* `HolBundle.Presentation.SingularMetric` の `multiplier` は大域的に定義したイデアル層。`multiplier_germ` で任意の枠の条件と一致し、`at_representative` で概至る所等しい重みを代入できる。半正なら `at_psh_weight` が標準の多重劣調和代表を使う。`classMultiplier` は III.2.112 の同値類上の定義。

## 例と付録の利用

III.2.63 の付録解答を形式化した `mini_exercise_2_63_i` と `mini_exercise_2_63_ii` を利用した。
正規交叉のとき `normal_crossing_ideal` は座標ごとの係数の床を指数とする単項式の生成イデアルとの等式を、`normal_crossing_factorization` は実際の近傍での因数分解を与える。使わない座標の係数は 0 にできる。
正次元の座標中心では `formula_189` を III.1 の正則芽へ移し、`radial_stalk` で局所環の極大イデアルの冪に戻した。指数は自然数の切り捨て減算で ⌊α⌋ + 1 − n。有界誤差を許す。`formula_190_i` と `formula_190_ii` はそれぞれ n と n+1 の場合である。連接性は次の III.2.134 の課題である。
