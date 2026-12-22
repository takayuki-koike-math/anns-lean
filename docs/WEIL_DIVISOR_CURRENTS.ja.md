# III.2.98　Weil 因子の積分カレント

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。旧入力なしで利用するには `remark_2_98_hom_direct` を使えます。

`import ANNS.ChapterIII.WeilDivisorCurrents` で利用できる。名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent`。
ANNS v1.2 p.454 に従い、D に付随する直線束 [D] とカレント T_D を区別する。

- `remark_2_98` は III.2.59 の各 Weil 因子 D に対して `∃! T, IsDivisorIntegral h a C K D T` を与える。`remark_2_98_hom` は全 Weil 因子群からテスト空間の連続双対への加法準同型を一意に定める。
- `family_exists` が III.2.72 の `DesingularizationInput` を III.2.96 の `source_of_resolution` 経由で用いる。`of_active_sources` には係数が非零の成分にだけ滑らかな固有改変を与えればよい。`smooth` はそれらの成分が滑らかなとき、`small` は周囲次元が 1 以下のときの無条件の存在。次元 0 では素因子はない。 任意次元の無条件の存在と加法準同型には [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) の `remark_2_98_hom_direct` を使えます。
- `Family.hasSum_on` は台を含むコンパクト集合と交わる非零の項に限る。`Family.continuous` は各段階での有限和の連続性から I.8 のテスト空間の位相に移る。
- `IsDivisorIntegral` の `finite_sum`、`support`、`compact`、`closed`、`bidegree`（n > 0）、`measures`、`positive`、`weak` が作用とその性質。最後の二つだけ有効性を仮定する。測度係数は非零の素因子の正則部分の和集合に集中する。
- `IsDivisorIntegral.add` と `zsmul`、`single_iff`、`compare_on`、`single_on` は解消の存在を仮定しない。局所比較にはテストの台との交わりがある成分の係数だけを使う。
