# III.2.121(i)・122・166・173・174　切断の位相と Čech 縮小

入口は `import ANNS.ChapterIII.CoherentTopology` です。[利用例](../Examples/CoherentTopology.lean) と [依存・公理検査](../Verification/CoherentTopologyAudit.lean) を用意しています。

主な名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` です。

1. III.2.166 の `CoherentSections.frechet` が各開集合上の切断に完備な局所凸位相を与えます。`quotient` は (217) の係数表示と商位相の一致、`independent` は局所表示・埋め込み・被覆を選び直したときの独立性です。`continuous_restriction`、`continuous_morphism`、`compact_restriction` から作用素としての性質を得ます。非被約構造を許します。被約構造層とコンパクト開位相との比較は別の入口 `ANNS.ChapterIII.SingularCompactOpen` の `ANNS.ChapterIII.Bumping.Runge.Singular.compact_open` にあります。
2. III.2.122 の呼び出しは `CoherentCech.locally_free` です。III.2.173 の `same_index` が連接層版で、`shrinking` は異なる有限添字集合間の細分にも対応します。元の開集合に含まれる縮小先の閉包がコンパクトで、コホモロジーの制限が全射なら、縮小先は有限次元かつ Hausdorff です。次数 0 でも成立し、縮小先が全空間を覆う必要はありません。
3. III.2.174 と III.2.121(i) は `CoherentCech.finite_hausdorff` と `locally_free_finite` を使えます。`finite_leray` で被覆を構成し、`derived` で II.3.61 の群と比較します。`quotient` が有限 Leray 被覆ごとの商写像、`refine` が細分との自然性を与えます。III.2.121(ii) の積分双対性には従来の [SerreGlobalDuality](../ANNS/ChapterIII/SerreGlobalDuality.lean) を使います。

ここでの位相比較の対象は有限 Leray 被覆と切断の複体です。可算 Leray 被覆と滑らかな Dolbeault 複体との位相比較は [III.2.161](COUNTABLE_LERAY_TOPOLOGY.ja.md) を参照してください。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
