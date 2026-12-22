# 章末問題 III.3　非特異射影平面曲線の次数と種数

`import ANNS.ChapterIII.SmoothPlaneCurves`。名前空間 `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve`。短い使用例は [SmoothPlaneCurves.lean](../Examples/SmoothPlaneCurves.lean) にあります。

## 利用方法

* `Equation d` は `Fin 3` で添字付けた複素係数の多項式、次数 d の斉次性、非零性をまとめます。`f.mk_mem` が非零代表元での評価と `f.locus` の所属を同一視します。
* `f.exercise_3_ii` は標準束、因子束、次数をまとめます。`f.degree_sum hr` は被約性だけを使い、成分ごとの次数の有限和を求めます。
* `hd : 1 ≤ d`、`hr : Intersection.Reduced f.weil`、`hs : f.Nonsingular` のもとで `f.exercise_3_iii hd hr hs` から零点集合の連結性、標準束と O(d−3) の制限の同型、種数 (d−1)(d−2)/2 を取り出せます。`f.degree_locus hd hr hs` は包含写像で制限した双対普遍直線束の次数を返します。
* 具体的な方程式の入力には `f.Simple` が便利です。各標準座標で方程式が消える点で微分が零でないことを確認すると `f.simple_reduced` と `f.simple_smooth` が両仮定を与えます。`f.genus_simple hd` はこの条件だけで使えます。

## 本文と Appendix の対応

(i) 任意の閉じた非特異複素曲線の随伴公式は `Adjunction.exercise_3_i_closed`。局所的な法方向を使います。正則な直和分解の仮定はありません。

(ii) 三つの標準座標での行列式を計算し、符号を補正した遷移関数から `canonical_iso` を得ます。斉次多項式を各座標で割って Cartier 因子を構成し、実際の因子束を `f.divisor_iso` で O(d) と同一視します。`h_squared` では異なる二本の座標直線がただ一点で横断的に交わることを用い、交点数の対称性から次数を計算します。

(iii) Appendix の階数 1 の議論には複素係数を使います。正の計量から `positive`、制限の自然性から `pull_c1C`、曲率積分と次数の比較から `algebraic_zero` を得ます。第二コホモロジーの次元が 1 なので、非特異な素因子への制限で消える類は零です。互いに素な台への制限は自明になり、`meet_primes` と局所的な成分の一意性から連結性が従います。この段階では被約性も不要です。

零点集合に誘導されたアトラス `f.riemann hr hs` に対し、素因子の解消からの写像が同相かつ正則で、茎に全射を誘導することを示し、`branch_degree` で両計算の次数を比較しています。`genus_1`、`genus_2`、`genus_3` は 0、0、1。さらに `conic` と `cubic` は射影直線表示と楕円曲線表示を与えます。`Diagonal.genus_eq` は全正次数の Fermat 曲線を扱い、`Diagonal.fermat_elliptic` は III.2.53 の既存アトラスそのものに適用します。

出典は ANNS v1.2 p.585、Appendix pp.906–908、III.2.128・143・145・167・177、(219)。[依存検査](../Verification/SmoothPlaneCurvesAudit.lean) では次数・連結性・種数・具体例の証明を追跡します。一般の特異点解消を外部仮定に追加していません。
