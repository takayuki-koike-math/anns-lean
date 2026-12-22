# III.2.96・98・99・103　固有な源との比較、一般の因子と切片

ANNS v1.2 pp.453–457。入口は `import ANNS.ChapterIII.RegularWeilCurrent`、名前空間は `ANNS.ChapterIII.RegularIntegration` です。[用例](../Examples/RegularWeilCurrent.lean) と [依存検査](../Verification/RegularWeilCurrentAudit.lean) を付けました。Oka 連携の第193–196分冊です。

## III.2.96 と III.2.98

- `source_eq_integral` は固有な源がある場合に、その上での計算と正則部分上の式 (172) を照合します。固有な源がある場合には `proper_iff` が使えます。源を与えない場合にも [`isIntegral_iff_regular`](../ANNS/ChapterIII/AnalyticIntegral.lean#L77) が両述語の同値を与えます。正則部分が空の場合も含みます。 現在は `isIntegral_iff_regular` により固有な源を指定せずに述語を比較できます。式 (173)・(175) も [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) を参照してください。
- `divisor h a C K` は純 n 次元の複素多様体上の Weil 因子群からカレントへの加法準同型です。試験形式の台を含むコンパクト集合を取れば、これと交わる非零係数の成分による有限和で値を計算できます。`remark_2_98_hom` はこの公式で決まる準同型の存在一意性、`remark_2_98` は個々の因子での存在一意性です。
- `divisor_integral` の各フィールドが閉性、台、コンパクト台の場合、正次元での双次数 (1,1)、測度係数、有効因子での半正値性と弱正形式での非負性を与えます。非コンパクトな台も許し、III.2.72 の特異点解消を仮定しません。`divisor_eq` で従来の因子積分との一致を確認できます。

## III.2.99 と III.2.103 への準備

`IsRegularIntegral.slices` は任意次元の正則部分で水平試験形式に対する切片の積分公式を与えます。`transverse_ae` と `clean_slices` で横断性が破れる例外値を除き、`ordinary_active` で零因子の非零係数をもつ全成分を同時に扱います。これらの補題に源の存在は不要です。式 (173) には [`theorem_2_99_direct`](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70)、式 (175) には [`theorem_2_103_direct`](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) を使えます。
