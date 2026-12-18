# III.2.78–79 と式 (170)　大域的な原始関数と対数周期

ANNS v1.2 pp.445–446 と Appendix pp.901–902。
入口は `import ANNS.ChapterIII.PluriharmonicObstruction`。
[利用例](../Examples/PluriharmonicObstruction.lean) と [依存検査](../Verification/PluriharmonicObstructionAudit.lean)。

## Mini-Exercise III.2.78

`ComplexGeometry.Atlas.HasPrimitive` はすべての許容座標で同じ大域関数 g が dg = ∂h を満たす条件。`Atlas.exercise_2_78_i` は開集合上で正則実部表示とこの意味の完全性が同値であることを示す。正則関数 F があるときは F/2 が原始関数になる。逆向きには原始関数の正則性と、残差の反正則性を使う。

`ComplexGeometry.HarmonicSequence.exercise_2_78_vanishing` は特異コホモロジー H¹(X,ℂ) が零なら大域表示を与え、`exercise_2_78_contractible` は可縮な場合を与える。Appendix のこの段階では de Rham 比較を使う。ここでは式 (170) の連結準同型で障害類を作り、II.3.85 の一次比較の単射性で特異コホモロジーへ移した。`Atlas.locally_path_connected` もチャートから導く。三角形分割や良い被覆を仮定する必要はない。

`Pluriharmonic.Punctured` の `exercise_2_78_ii` は C* 上の log|z| の例。`branch_near` により各点の周りで対数の枝を取り、`double_logNorm_D` で 2∂log|z| の係数を 1/z と同定する。単位円を正向きに一周した ∂log|z| の積分は `logNorm_period` により πi。

## 式 (170) と Mini-Exercise III.2.79

* `HarmonicSequence.formula_170` は複素ベクトル空間の層の短完全性。`direct_bilimit` が中央項の直和の普遍性を与える。写像は c ↦ (c,−c) と (f,g) ↦ f+g。`hol_eq` は既存の正則関数の層との照合であり、`Atlas.not_closed_mul` は正則関数倍に関する反例。
* `Punctured.exercise_2_79` の存在と一意性の対象は係数 λ。正則項と反正則項の選び方には定数の自由度が残る。指数写像で引き戻し、周期 2πi に対する二つの項の差が互いに反対の定数になることを示す。線形項を補正して C* に降ろすと λ log|z| が残る。`Represents.period_formula` が Appendix と同じ周期の式を与える。
* `HarmonicSequence.quotient` は大域的な多重調和切断を正則・反正則の和で割った商から ℂ への線形同型。`quotient_log` は log|z| の類を 1 に送る。`quotientInjection` と `quotientInjection_mk` はこの商から一次の層コホモロジーへの加法的単射と連結準同型との関係を与える。商の次元は周期から直接求めた。

すべての先頭に `ANNS.ChapterIII` を補う。複素平面の開集合上での関数は全平面からの関数として表し、C* の外での値は判定に使わない。
