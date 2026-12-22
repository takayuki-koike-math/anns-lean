# III.2.132　コンパクト台付き Serre 双対

ANNS v1.2 pp.479–481。入口は `import ANNS.ChapterIII.SerreWithSupports`。
[利用例](../Examples/SerreWithSupports.lean) と [依存・公理の検査](../Verification/SerreWithSupportsAudit.lean)。

## 代表元から使う

`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners` の `B` は束と双対束の対。
通常の束には `Partners.evaluation E.data` を使う。底の計量 `g` は密度と積分の表示に使い、束の Hermitian 計量は引数に取らない。
`C,D` は III.2.115 の被覆、`L` はコンパクト排尽。純次元 n に対し p+k=q+l=n と取る。

* `pairingSupport_class` で通常の閉形式 v と台付き閉形式 w の値を `B.integrate g w v` に帰着できる。Stokes の符号は `supports_dbar` にある。台付き微分は III.2.115 の `dc` そのもの。
* `B.iota g C D L p q k l` は台付き群から通常群の強双対へ、`B.iotaC g C D L p q k l` は通常群から台付き群の強双対へ送る。値の一致は `iotaC_apply`。一般の X で二つとも構成し、`continuous_iotaC` は後者の強連続性を示す。商の有界集合すべてを使う。被覆上の点評価、閉グラフ定理、コンパクト集合上の一様評価、各段からの連続性、I.8 の `FullTestDuality.strong_of_separate` を順に利用した。
* コンパクトなら `iotaCompact` と `iotaCCompact` が位相線形同型。III.2.121 による有限次元性と、台付き複体の安定化を使う。両方向の座標カレント比較 `supportedCurrent_bijective`、`ordinaryCurrent_bijective` もここでは証明済み。

## 一般の場合の境界

`ANNS.ChapterIII.DolbeaultQuotient` で `duality_surjective` は Hahn–Banach による全射、`duality_bijective_iff` は Fréchet 複体の次次数の Hausdorff 性との同値。次数 0 の分母も処理する。`ExactTranspose` は (v) をコンパクト台付き形式の連続双対で表し、`ExactPrimal` は (vi) を表す。後者で試す形式の閉性は仮定せず、完全カレントで試して導く。符号のついた二つの転置は `asSupported_signed` と `asOrdinary_signed` で比較している。

非コンパクトな X の `theorem_2_132_of_comparison` は条件付きである。台付き次数を l+1 として六条件を `List.TFAE` にまとめた。最上次数は `above_top` と `iota_top` を参照。
未証明の箇所は以下のとおり。

1. III.2.116 の分布係数によるコホモロジーと、連続双対複体の比較。微分形式からの写像を構成し、III.2.116 を使って具体的な `supportedCurrent` と `ordinaryCurrent` を定義した。二つの次数で必要な全射性または全単射性を仮定している。III.2.116 自体の再仮定はない。
2. `iota` の強連続性および、全単射時の二方向の開写像性。原文は [Oh5, §1.4.3, Th. 1.33]、[Cas, §3, Ths. 4–5, §5, Th. 1]、[Lau, Th. 2.1, p.427] を使う。これらは定理の引数として残し、新しい公理を設けていない。
