# III.2.59–60　Weil 因子と超曲面の局所方程式

ANNS v1.2 pp.433–434。入口は `import ANNS.ChapterIII.DivisorsAndEquations`。
主な名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` の下の
`Weil` と `LocalEquation`。[利用例](../Examples/DivisorsAndEquations.lean) と
[依存検査](../Verification/DivisorsAndEquationsAudit.lean) を併記した。

## III.2.59

- `Weil.IsPrimeDivisor` は既約で純余次元 1 の解析集合を表す。`on_manifold` で複素多様体上の既約超曲面の定義と、`on_pure_space` で純 n 次元の場合の次元条件と照合する。自然数の切り捨て減算が n = 0 で余分な成分を作らないように、正の次元を明記した。
- `Weil.Divisor R` は各素因子の整数係数のうち非零の項が局所有限なものからなる加法群。`Effective` は係数の非負性、`on_compact` はコンパクト集合と交わる非零項の有限性、`analytic_support` は台の解析性を与える。
- `Weil.restrict i h` は開埋め込み i に沿う加法群準同型。開集合で既約成分が分裂した場合も、それぞれに元の係数を与える。`support_restrict` と `restrict_comp` は対象側の `ConstantDim` の下で台の逆像公式と制限の推移性を与える。証明は III.2.45 の既約成分の被覆と局所有限性を経由する。この部分は [III.2.45 の依存関係](GLOBAL_GEOMETRY.ja.md) に従い、Oka の一般の解析集合に関する定理を通じて `Oka.Stein.IsStein.cartan` を使う。

## III.2.60

`LocalEquation.proposition_2_60 ha x` は x の近傍 U とその上の一つの正則関数 f を与える。U のどの部分開集合でも消滅イデアルの切断は f の制限で生成される。`Generates.quotient` は切断ごとの商の存在と一意性、`overlap` は異なる方程式の共通部分での単元倍の関係を表す。台の外では f = 1 を選べる。

1. 点での局所枝を近傍上に実現し、I.5.19、III.2.5 と次元公式から各枝に素元を取る。
2. III.2.37 と互いに同伴でない素元の積の整除性により、全枝の消滅イデアルが重複のない積で生成されることを示す。
3. III.2.163 の有限生成性で一つの近傍を取り、芽での割り算を層の貼り合わせにより切断に持ち上げる。

この二項目に追加の外部仮定はない。
