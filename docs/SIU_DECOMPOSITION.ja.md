# III.2.103、式 (175)　Siu 分解

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。旧入力なしで利用するには `theorem_2_103_direct` を使えます。

`import ANNS.ChapterIII.SiuDecomposition` で使える。ANNS v1.2 p.457。
主な名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu`。

[解析性と曲面の最終定理](SIU_ANALYTICITY.ja.md) は `ANNS.ChapterIII.SiuAnalyticity` から使えます。以下の `LocalPotentials` は III.2.118、`AnalyticInput` は III.2.134 を使って証明済みです。任意の正の複素次元で素因子の積分カレントを直接構成した最終定理は [`theorem_2_103_direct`](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) です。

## 中間定理の入口と入力の範囲

- `theorem_2_103` は正の純次元で、閉かつ半正の (1,1)-カレントから `Result` を与える。
  `Result.decomposition` で存在と一意性、`Result.for_potential` で指定した局所ポテンシャルの同値類に対する `Conclusion` が得られる。
  `Conclusion.loci` は全ての正の実数しきい値に対する閉性・解析性・余次元、`Conclusion.identify` は任意の分解の各係数と収束の同定。
- `LocalPotentials` は III.2.118 に対応する局所表示の存在。対象は試験形式の強双対の元であり、
  `Represents` は III.2.99 の全方向のテスト上で作用を照合する。表示の一意性は III.2.100 を使って証明した。
- `AnalyticInput` は [De3, Theorem (2.10)] の (1,1) の場合から、正の**有理数**しきい値の上位集合が解析的であるという部分を取る。
  実数しきい値は `rational_iff` と固定版 Oka の `Grauert.AnalyticSets.arbitrary` で回収した。
  曲線では `pole_card_bound` が円板内の極の個数を境界の上界と内点の値から抑え、`curve_levels` が解析性を証明する。
  `curve` は局所表示の存在だけを仮定し、`Residual.on_curve` は残余の全 Lelong 数が零と示す。
- III.2.72 の `Resolution.DesingularizationInput` は III.2.96 による積分カレントの存在にだけ用いた。 [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) の `theorem_2_103_direct` と `formula_175_direct` はこの仮定を除いています。
  積分カレントの族が既にあれば `with_terms`、全ての素因子が滑らかなら `of_smooth_primes` が使える。
  既約成分の分解には III.2.45 を通じて Oka の証明済みの Cartan の定理を使う。

## 証明の構成

1. `Integration.Lelong.Cuts.displays` は大域方程式を持たない素因子にも適用できる局所 Lelong–Poincaré 公式。
   ほとんど全ての平行直線が正則部分に横断的に交わり、そこで局所方程式の位数が 1 であることを使う。
2. `removal` は各素因子 P について λ = inf {ν(T,x) | x ∈ P} まで T − λ[P] が閉かつ半正と証明する。
   まず係数を少し小さくして直線上で劣調和性を示し、I.9 の mini-exercise、Fubini、局所分割を使って全試験形式へ戻す。
   `ScalarTests.perturb` は滑らかな強正値形式の分解を滑らかに選べるという仮定を避けるため、固定した強正値形式を微量加える。
   二つの極限を取って元の形式と上限係数に戻る。この向きには上記三入力がどれも要らない。
   `prime_bound` は差のポテンシャルに局所方程式の対数を足して逆向きを示す。`removable_iff` は両者の結合。
3. 別の素因子を引いても下限が変わらないことを稠密性と上半連続性で示し、有限和の一斉除去に移る。
   `uniform_majorant` は任意の試験形式に対して全素因子に共通の強正値の優関数を作る。
   `Below.absolute` で各試験形式上の絶対収束、`Below.converges` で弱極限がカレントとなることを示す。
   連続性は I.6 の台を固定した Fréchet 空間で Banach–Steinhaus を使い LF 空間へ移す。
4. `splitting` は残余の次元条件を置く前から、各下限が取り出した係数と残りの下限の和になると示す。
   `IsDecomposition.eq` は上位集合の解析性を新たに仮定せず二分解を同定する。
   `construct` が最大係数の和の残余に余次元 2 以上の条件を証明する。`Residual` は空集合の次元も扱うため dim + 2 ≤ n を使う。
5. `IsDecomposition` は添字を既約超曲面そのものとし、不使用の係数を 0 で延長する。可算性や係数の公式は条件に含めない。
   `formula_175` は正の係数の台だけの弱和。`IsDecomposition.reindex` は任意の全単射による番号付け。
   `Identified` では成分の特徴づけ、各正の下限ごとの局所有限性、可算性、真の解析部分集合の可算和の外での一般値とその稠密性も得る。

ANNS が引用する [De3, Lemma (2.17), Theorem (2.18)] の分解・一意性を追加公理としていない。
ここでは (1,1) の場合だけを扱う。
